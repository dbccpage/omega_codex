import Mathlib
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.ExponentialEstimates
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicPeriodAnalysis.KummerTheory.PolynomialGaussNorm

namespace AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory

open IsUltrametricDist MvPolynomial

noncomputable section

lemma ultrametric_norm_eq_of_norm_sub_lt₂ {L : Type*} [NormedField L] [IsUltrametricDist L] {a b : L}
    (h : ‖a - b‖ < ‖b‖) : ‖a‖ = ‖b‖ := by
  have h1 : ‖a‖ ≤ ‖b‖ := by
    have := norm_add_le_max b (a - b)
    have e1 : b + (a - b) = a := by ring
    rw [e1] at this
    exact this.trans (max_le le_rfl h.le)
  have h2 := norm_add_le_max a (-(a - b))
  have e : a + -(a - b) = b := by ring
  rw [e, norm_neg] at h2
  refine le_antisymm h1 ?_
  by_contra hc
  push Not at hc
  exact absurd h2 (not_le.mpr (max_lt hc h))

lemma ultrametric_norm_sub_add_lt {L : Type*} [NormedField L] [IsUltrametricDist L] {a b c : L} {K : ℝ}
    (ha : ‖a‖ < K) (hb : ‖b‖ < K) (hc : ‖c‖ < K) : ‖a - b + c‖ < K := by
  have h1 := norm_add_le_max (a - b) c
  have h2 := norm_add_le_max a (-b)
  rw [norm_neg, ← sub_eq_add_neg] at h2
  exact lt_of_le_of_lt h1 (max_lt (lt_of_le_of_lt h2 (max_lt ha hb)) hc)

theorem expNotPthPower_of {F L : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] {p g : ℕ} [hp : Fact p.Prime]
    (hF : extendsPadicNorm F p) (rh : Fin g → ℝ) (hrh : ∀ i, 0 < rh i)
    (φ : MvPolynomial (Fin g) F →+* L) (hG : isGaussFieldOfPolydisc rh φ)
    (f : MvPolynomial (Fin g) F) (hf : isMultiaffineNoConst f)
    (hlo : padicExpRadius p / p < ‖φ f‖) (hhi : ‖φ f‖ < padicExpRadius p) (z : L) :
    z ^ p ≠ normedFieldExpSeries₂ (φ f) := by
  intro hz
  have hN : ∀ a, ‖φ a‖ = polyGaussNorm rh a := hG.1
  have hnatF : ∀ n : ℕ, ‖(n : F)‖ ≤ 1 := norm_natCast_le_one_of_extendsPadicNorm hF
  have hL : extendsPadicNorm L p := by
    intro n
    have e : (n : L) = φ (C (n : F)) := by
      rw [map_natCast (C : F →+* MvPolynomial (Fin g) F) n, map_natCast φ n]
    rw [e, hN, polyGaussNorm_C₂ hrh, hF n]
  have hom := padicExpRadius_pos (p := p)
  have hpinv := inv_prime_lt_one₃ (p := p)
  have hpL : ‖((p : ℕ) : L)‖ = (p : ℝ)⁻¹ := norm_prime_of_extendsPadicNorm hL
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.out.pos
  have hom_p : 0 < padicExpRadius p / p := div_pos hom hp0
  have hY0 : 0 < ‖φ f‖ := hom_p.trans hlo
  obtain ⟨-, hE⟩ := (expSecondOrderEstimate_of (p := p) L) hp.out hL (φ f) hhi
  have hE' : ‖normedFieldExpSeries₂ (φ f) - 1 - φ f‖ < ‖φ f‖ := by
    refine lt_of_le_of_lt hE ?_
    rw [div_lt_iff₀ hom, pow_two]
    exact mul_lt_mul_of_pos_left hhi hY0
  have hE1 : ‖normedFieldExpSeries₂ (φ f) - 1‖ = ‖φ f‖ := ultrametric_norm_eq_of_norm_sub_lt₂ hE'
  have hzx : (1 + (z - 1)) ^ p = normedFieldExpSeries₂ (φ f) := by
    have e : 1 + (z - 1) = z := by ring
    rw [e]; exact hz
  rcases le_or_gt ‖z - 1‖ (padicExpRadius p) with hx | hx
  · have h := (onePlusPowSmallBound_of (p := p) L) hp.out hL (z - 1) hx
    rw [hzx, hE1] at h
    exact absurd hlo (not_lt.mpr h)
  have hx0 : 0 < ‖z - 1‖ := hom.trans hx
  have hl := (onePlusPowLargeBound_of (p := p) L) hp.out hL (z - 1) hx
  rw [hzx] at hl
  have hxp : ‖(z - 1) ^ p‖ = ‖z - 1‖ ^ p := norm_pow _ _
  have hyx' : ‖normedFieldExpSeries₂ (φ f) - 1‖ = ‖(z - 1) ^ p‖ := ultrametric_norm_eq_of_norm_sub_lt₂ (by rwa [hxp])
  have hYx : ‖φ f‖ = ‖z - 1‖ ^ p := by rw [← hE1, hyx', hxp]
  have hyxp : ‖φ f - (z - 1) ^ p‖ < ‖φ f‖ := by
    have e : φ f - (z - 1) ^ p =
        -(normedFieldExpSeries₂ (φ f) - 1 - φ f) + (normedFieldExpSeries₂ (φ f) - 1 - (z - 1) ^ p) := by ring
    rw [e]
    refine lt_of_le_of_lt (norm_add_le_max _ _) (max_lt ?_ ?_)
    · rw [norm_neg]; exact hE'
    · rw [hYx]; exact hl
  obtain ⟨u, v, hv, huv⟩ := hG.2 (z - 1) ‖z - 1‖ hx0
  have hw : ‖φ u / φ v‖ = ‖z - 1‖ := ultrametric_norm_eq_of_norm_sub_lt₂ (by rwa [norm_sub_rev])
  have hxw : ‖(z - 1) ^ p - (φ u / φ v) ^ p‖ < ‖z - 1‖ ^ p := by
    rw [← geom_sum₂_mul, norm_mul]
    have hs : ‖∑ i ∈ Finset.range p, (z - 1) ^ i * (φ u / φ v) ^ (p - 1 - i)‖ ≤
        ‖z - 1‖ ^ (p - 1) := by
      apply norm_sum_le_of_forall_le_of_nonneg (by positivity)
      intro i hi
      rw [Finset.mem_range] at hi
      rw [norm_mul, norm_pow, norm_pow, hw, ← pow_add]
      apply le_of_eq; congr 1; omega
    calc _ ≤ ‖z - 1‖ ^ (p - 1) * ‖z - 1 - φ u / φ v‖ :=
          mul_le_mul_of_nonneg_right hs (norm_nonneg _)
      _ < ‖z - 1‖ ^ (p - 1) * ‖z - 1‖ := mul_lt_mul_of_pos_left huv (pow_pos hx0 _)
      _ = ‖z - 1‖ ^ p := (pow_prime_eq_pow_pred_mul (p := p) _).symm
  have hyw : ‖φ f - (φ u / φ v) ^ p‖ < ‖φ f‖ := by
    have e : φ f - (φ u / φ v) ^ p = (φ f - (z - 1) ^ p) + ((z - 1) ^ p - (φ u / φ v) ^ p) := by
      ring
    rw [e]
    exact lt_of_le_of_lt (norm_add_le_max _ _) (max_lt hyxp (by rw [hYx]; exact hxw))
  have hV : 0 < ‖φ v‖ := norm_pos_iff.mpr hv
  have hu : φ u = φ u / φ v * φ v := (div_mul_cancel₀ _ hv).symm
  have hUn : ‖φ u‖ = ‖z - 1‖ * ‖φ v‖ := by rw [hu, norm_mul, hw]
  have hUp : ‖φ u‖ ^ p = ‖φ f‖ * ‖φ v‖ ^ p := by rw [hUn, mul_pow, hYx]
  have hR : φ (f * v ^ p - u ^ p) = (φ f - (φ u / φ v) ^ p) * φ v ^ p := by
    rw [map_sub, map_mul, map_pow, map_pow]
    conv_lhs => rw [hu]
    ring
  have hRn : ‖φ (f * v ^ p - u ^ p)‖ < ‖φ f‖ * ‖φ v‖ ^ p := by
    rw [hR, norm_mul, norm_pow]
    exact mul_lt_mul_of_pos_right hyw (pow_pos hV _)
  have hf0 : f ≠ 0 := by
    rintro rfl
    simp at hY0
  obtain ⟨i, hi⟩ := exists_polyGaussNorm_le_mul_pderiv hrh f hf hf0
  have hr : 0 < rh i := hrh i
  have hi' : ‖φ f‖ ≤ rh i * ‖φ (pderiv i f)‖ := by rw [hN, hN]; exact hi
  have hder : ∀ a, ‖φ (pderiv i a)‖ * rh i ≤ ‖φ a‖ := fun a => by
    rw [hN, hN, mul_comm]; exact gauss_pderiv_le hrh hnatF a i
  have hid : pderiv i f * v ^ p = pderiv i (f * v ^ p - u ^ p)
      - (p : MvPolynomial (Fin g) F) * f * v ^ (p - 1) * pderiv i v
      + (p : MvPolynomial (Fin g) F) * u ^ (p - 1) * pderiv i u := by
    rw [map_sub, Derivation.leibniz, Derivation.leibniz_pow, Derivation.leibniz_pow]
    simp only [smul_eq_mul, nsmul_eq_mul]
    ring
  have hmap : φ (pderiv i f) * φ v ^ p = φ (pderiv i (f * v ^ p - u ^ p))
      - (p : L) * φ f * φ v ^ (p - 1) * φ (pderiv i v)
      + (p : L) * φ u ^ (p - 1) * φ (pderiv i u) := by
    have h := congrArg φ hid
    simp only [map_add, map_sub, map_mul, map_pow, map_natCast] at h ⊢
    linear_combination h
  set K := ‖φ f‖ * ‖φ v‖ ^ p / rh i with hK
  have ht1 : ‖φ (pderiv i (f * v ^ p - u ^ p))‖ < K := by
    rw [hK, lt_div_iff₀ hr]
    exact lt_of_le_of_lt (hder _) hRn
  have ht2 : ‖(p : L) * φ f * φ v ^ (p - 1) * φ (pderiv i v)‖ < K := by
    rw [hK, lt_div_iff₀ hr, norm_mul, norm_mul, norm_mul, norm_pow, hpL]
    calc (p : ℝ)⁻¹ * ‖φ f‖ * ‖φ v‖ ^ (p - 1) * ‖φ (pderiv i v)‖ * rh i
        = (p : ℝ)⁻¹ * ‖φ f‖ * ‖φ v‖ ^ (p - 1) * (‖φ (pderiv i v)‖ * rh i) := by ring
      _ ≤ (p : ℝ)⁻¹ * ‖φ f‖ * ‖φ v‖ ^ (p - 1) * ‖φ v‖ := by
          gcongr
          exact hder v
      _ = (p : ℝ)⁻¹ * (‖φ f‖ * ‖φ v‖ ^ p) := by
          rw [pow_prime_eq_pow_pred_mul (p := p) ‖φ v‖]; ring
      _ < 1 * (‖φ f‖ * ‖φ v‖ ^ p) :=
          mul_lt_mul_of_pos_right hpinv (mul_pos hY0 (pow_pos hV _))
      _ = ‖φ f‖ * ‖φ v‖ ^ p := one_mul _
  have ht3 : ‖(p : L) * φ u ^ (p - 1) * φ (pderiv i u)‖ < K := by
    rw [hK, lt_div_iff₀ hr, norm_mul, norm_mul, norm_pow, hpL]
    calc (p : ℝ)⁻¹ * ‖φ u‖ ^ (p - 1) * ‖φ (pderiv i u)‖ * rh i
        = (p : ℝ)⁻¹ * ‖φ u‖ ^ (p - 1) * (‖φ (pderiv i u)‖ * rh i) := by ring
      _ ≤ (p : ℝ)⁻¹ * ‖φ u‖ ^ (p - 1) * ‖φ u‖ := by
          gcongr
          exact hder u
      _ = (p : ℝ)⁻¹ * (‖φ f‖ * ‖φ v‖ ^ p) := by
          rw [mul_assoc, ← pow_prime_eq_pow_pred_mul (p := p) ‖φ u‖, hUp]
      _ < 1 * (‖φ f‖ * ‖φ v‖ ^ p) :=
          mul_lt_mul_of_pos_right hpinv (mul_pos hY0 (pow_pos hV _))
      _ = ‖φ f‖ * ‖φ v‖ ^ p := one_mul _
  have hA := ultrametric_norm_sub_add_lt ht1 ht2 ht3
  rw [← hmap, norm_mul, norm_pow, hK, lt_div_iff₀ hr] at hA
  have hA' : (‖φ (pderiv i f)‖ * rh i) * ‖φ v‖ ^ p < ‖φ f‖ * ‖φ v‖ ^ p := by
    calc (‖φ (pderiv i f)‖ * rh i) * ‖φ v‖ ^ p = ‖φ (pderiv i f)‖ * ‖φ v‖ ^ p * rh i := by ring
      _ < _ := hA
  have hfin := lt_of_mul_lt_mul_right hA' (pow_nonneg hV.le _)
  linarith

theorem kummerExpRootAdjoinIsField_of {F L : Type*} [NontriviallyNormedField F] [IsUltrametricDist F]
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] {p g : ℕ} [hp : Fact p.Prime]
    (hF : extendsPadicNorm F p) (rh : Fin g → ℝ) (hrh : ∀ i, 0 < rh i)
    (φ : MvPolynomial (Fin g) F →+* L) (hG : isGaussFieldOfPolydisc rh φ)
    (f : MvPolynomial (Fin g) F) (hf : isMultiaffineNoConst f)
    (hlo : padicExpRadius p / p < ‖φ f‖) (hhi : ‖φ f‖ < padicExpRadius p) :
    IsField (AdjoinRoot (Polynomial.X ^ p - Polynomial.C (normedFieldExpSeries₂ (φ f)))) := by
  have : Fact (Irreducible (Polynomial.X ^ p - Polynomial.C (normedFieldExpSeries₂ (φ f)))) :=
    ⟨X_pow_sub_C_irreducible_of_prime hp.out
      (fun b => expNotPthPower_of hF rh hrh φ hG f hf hlo hhi b)⟩
  exact Field.toIsField _

end

end AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory
