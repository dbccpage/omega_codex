import Gln.ArtinConjecture.GaloisFields.LFunctions.CutoffOperators.ShortMonomials
set_option autoImplicit false
open MeasureTheory Complex Real
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CutoffOperatorEstimate
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.LabelledConfigurationBounds

variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam)

abbrev ev (w : W.Pt i) : (W.Pt i → ℂ) →+* ℂ := Pi.evalRingHom (fun _ => ℂ) w

lemma coeff_formalExp_eq_sum_range_sum {R : Type} [CommRing R] [Algebra ℂ R] (L : MvPowerSeries B.P R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (powerSeriesExp L) =
      ∑ k ∈ Finset.range (μ.sum (fun _ k => k) + 1), ((k.factorial : ℂ)⁻¹) • MvPowerSeries.coeff μ (L ^ k) := rfl

lemma coeff_lin {R : Type} [CommRing R] [Algebra ℂ R] (l : B.P → R) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (lin l) = ∑ p ∈ μ.support, if μ = Finsupp.single p 1 then l p else 0 := rfl

lemma coeff_quad {R : Type} [CommRing R] [Algebra ℂ R] (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (quad : MvPowerSeries B.P R) =
      ∑ p ∈ μ.support, if μ = Finsupp.single p 1 + Finsupp.single (bar p) 1 then 1 else 0 := rfl

lemma map_eval_formalExp (w : W.Pt i) (L : MvPowerSeries B.P (W.Pt i → ℂ)) :
    MvPowerSeries.map (ev W i w) (powerSeriesExp L) = powerSeriesExp (MvPowerSeries.map (ev W i w) L) := by
  ext μ
  rw [MvPowerSeries.coeff_map, coeff_formalExp_eq_sum_range_sum, coeff_formalExp_eq_sum_range_sum, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← map_pow, MvPowerSeries.coeff_map]; rfl

lemma lin_map (w : W.Pt i) (l : B.P → W.Pt i → ℂ) :
    MvPowerSeries.map (ev W i w) (lin l) = lin (fun p => l p w) := by
  ext μ
  rw [MvPowerSeries.coeff_map, coeff_lin, coeff_lin, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> rfl

lemma quad_map (w : W.Pt i) :
    MvPowerSeries.map (ev W i w) (quad : MvPowerSeries B.P (W.Pt i → ℂ)) = quad := by
  ext μ
  rw [MvPowerSeries.coeff_map, coeff_quad, coeff_quad, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma smul_map (w : W.Pt i) (c : ℂ) (Φ : MvPowerSeries B.P (W.Pt i → ℂ)) :
    MvPowerSeries.map (ev W i w) (c • Φ) = c • MvPowerSeries.map (ev W i w) Φ := by
  ext μ
  rw [MvPowerSeries.coeff_map]
  rfl

lemma lin_add {R : Type} [CommRing R] [Algebra ℂ R] (l l' : B.P → R) :
    lin l + lin l' = lin (l + l') := by
  ext μ
  rw [map_add, coeff_lin, coeff_lin, coeff_lin, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  split_ifs <;> simp

lemma coeff0_lin {R : Type} [CommRing R] [Algebra ℂ R] (l : B.P → R) :
    MvPowerSeries.coeff 0 (lin l) = 0 := by
  rw [coeff_lin]; simp

lemma coeff0_quad {R : Type} [CommRing R] [Algebra ℂ R] :
    MvPowerSeries.coeff 0 (quad : MvPowerSeries B.P R) = 0 := by
  rw [coeff_quad]; simp

def BiasDifferenceExpSeries (c : Consts) (e₂ : ℝ) (z z' : W.Pt i) : MvPowerSeries B.P (W.Pt i → ℂ) :=
  powerSeriesExp (lin fun p (_ : W.Pt i) => β W c i e₂ p z' - β W c i e₂ p z)

lemma coeff_Ws_eq_coeff_Ws_mul_Eser (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (c : Consts) (e₂ : ℝ) (z z' : W.Pt i) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (BiasedQuadraticExpSeries W c i e₂) z' = MvPowerSeries.coeff μ (BiasedQuadraticExpSeries W c i e₂ * BiasDifferenceExpSeries W i c e₂ z z') z := by
  have key : MvPowerSeries.map (ev W i z) (BiasedQuadraticExpSeries W c i e₂ * BiasDifferenceExpSeries W i c e₂ z z') =
      MvPowerSeries.map (ev W i z') (BiasedQuadraticExpSeries W c i e₂) := by
    rw [map_mul]
    simp only [BiasedQuadraticExpSeries, BiasDifferenceExpSeries, map_eval_formalExp, map_add, lin_map, smul_map, quad_map]
    rw [← (hX B.toPlaces ℂ).1 _ _ (by rw [map_add, coeff0_lin, MvPowerSeries.coeff_smul, coeff0_quad]; simp)
      (coeff0_lin _)]
    congr 1
    rw [add_right_comm, lin_add]
    congr 2
    ext p; simp
  have := congrArg (MvPowerSeries.coeff μ) key
  rw [MvPowerSeries.coeff_map, MvPowerSeries.coeff_map] at this
  exact this.symm

lemma coeff_Eser_apply_eq (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (c : Consts) (e₂ : ℝ) (z z' w w' : W.Pt i) (μ : B.P →₀ ℕ) :
    MvPowerSeries.coeff μ (BiasDifferenceExpSeries W i c e₂ z z') w = MvPowerSeries.coeff μ (BiasDifferenceExpSeries W i c e₂ z z') w' := by
  simp only [BiasDifferenceExpSeries, (hX B.toPlaces (W.Pt i → ℂ)).2.2.2.1]
  simp only [Pi.smul_apply, Finsupp.prod, Finset.prod_apply, Pi.pow_apply]

lemma act_const (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hA : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts) (e₂ : ℝ)
    (z z' w w' : W.Pt i) (η : ℝ → ℂ) (Y0 : ℝ) (hη : ∀ x, Y0 < x → η x = 0) (u : ℂ) :
    act W i η (BiasDifferenceExpSeries W i c e₂ z z') u w = act W i η (BiasDifferenceExpSeries W i c e₂ z z') u w' := by
  have h1 := isExponentialSumOnLine_action hM W hA i η Y0 hη (BiasDifferenceExpSeries W i c e₂ z z') w u.re u rfl
  have h2 := isExponentialSumOnLine_action hM W hA i η Y0 hη (BiasDifferenceExpSeries W i c e₂ z z') w' u.re u rfl
  simp only at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_Eser_apply_eq W i hX c e₂ z z' w w' μ]

lemma act_point (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hX : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hA : B.toPlaces.HasBoundedNormMultiplicity) (c : Consts) (e₂ : ℝ) (η : ℝ → ℂ)
    (Y0 : ℝ) (hη : ∀ x, Y0 < x → η x = 0) (z z' : W.Pt i) (u : ℂ) :
    act W i η (BiasedQuadraticExpSeries W c i e₂) u z' = act W i η (BiasedQuadraticExpSeries W c i e₂ * BiasDifferenceExpSeries W i c e₂ z z') u z := by
  have h1 := isExponentialSumOnLine_action hM W hA i η Y0 hη (BiasedQuadraticExpSeries W c i e₂) z' u.re u rfl
  have h2 := isExponentialSumOnLine_action hM W hA i η Y0 hη (BiasedQuadraticExpSeries W c i e₂ * BiasDifferenceExpSeries W i c e₂ z z') z u.re u rfl
  simp only at h1 h2
  rw [h1, h2]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [coeff_Ws_eq_coeff_Ws_mul_Eser W i hX c e₂ z z' μ]

lemma mem_shortMonomials_iff_length_le (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (Y : ℝ) (μ : B.P →₀ ℕ) :
    μ ∈ Sfin hM hA Y ↔ (len μ : ℝ) ≤ Y := by
  simp [Sfin]

lemma log_len_add (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (μ μ' : B.P →₀ ℕ) :
    Real.log (len (μ + μ')) = Real.log (len μ) + Real.log (len μ') := by
  rw [((hM B.toPlaces hA).2.2.2.1 μ μ').1]
  push_cast
  exact Real.log_mul (by have := len_ge_one hM hA μ; positivity) (by have := len_ge_one hM hA μ'; positivity)

lemma act_mul_op (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hA : B.toPlaces.HasBoundedNormMultiplicity) (η η' : ℝ → ℂ) (Y0 Y1 : ℝ) (hY : Y0 ≤ Y1)
    (hint : Integrable (fun θ : ℝ => hat η (θ * I)))
    (hinv : ∀ ν : ℝ, ∫ θ : ℝ, exp (-((ν : ℂ) * (θ * I))) * hat η (θ * I) = 2 * π * η ν)
    (hη : ∀ x, Y0 < x → η x = 0) (hη' : ∀ x, Y1 < x → η' x = 0)
    (hprod : ∀ a b, 0 ≤ a → 0 ≤ b → η' a * η' b * η (a + b) = η (a + b))
    (Φ Ψ : MvPowerSeries B.P (W.Pt i → ℂ)) (z : W.Pt i) (u : ℂ) :
    act W i η (Φ * Ψ) u z = op η (fun v => act W i η' Φ v z * act W i η' Ψ v z) u := by
  have hE := isExponentialSumOnLine_mul u.re _ _ _ _ _ _ _ _ (isExponentialSumOnLine_action hM W hA i η' Y1 hη' Φ z u.re) (isExponentialSumOnLine_action hM W hA i η' Y1 hη' Ψ z u.re)
  rw [cutoffOperator_eq_sum_exp η hint hinv u.re _ _ _ _ hE u rfl]
  have h1 := isExponentialSumOnLine_action hM W hA i η Y0 hη (Φ * Ψ) z u.re u rfl
  simp only at h1
  rw [h1]
  set S0 := Sfin hM hA (Real.exp Y0)
  set S1 := Sfin hM hA (Real.exp Y1)
  set G : (B.P →₀ ℕ) × (B.P →₀ ℕ) → ℂ := fun p => η (Real.log (len p.1) + Real.log (len p.2)) *
    (mono W.φ p.1 * MvPowerSeries.coeff p.1 Φ z) * (mono W.φ p.2 * MvPowerSeries.coeff p.2 Ψ z) *
    exp (-(((Real.log (len p.1) + Real.log (len p.2) : ℝ) : ℂ) * u)) with hG
  have hL : ∀ μ ∈ S0, η (Real.log (len μ)) * mono W.φ μ * MvPowerSeries.coeff μ (Φ * Ψ) z *
      exp (-((Real.log (len μ) : ℂ) * u)) = ∑ p ∈ Finset.HasAntidiagonal.antidiagonal μ, G p := by
    intro μ _
    rw [MvPowerSeries.coeff_mul, Finset.sum_apply, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    subst hp
    rw [hG]; simp only
    rw [log_len_add hM hA, ((hM B.toPlaces hA).2.2.2.1 p.1 p.2).2.2 W.φ, Pi.mul_apply]
    push_cast; ring
  rw [Finset.sum_congr rfl hL, ← Finset.sum_biUnion]
  · have hsub : S0.biUnion (fun μ => Finset.HasAntidiagonal.antidiagonal μ) ⊆ S1 ×ˢ S1 := by
      intro p hp
      simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal] at hp
      obtain ⟨μ, hμ, rfl⟩ := hp
      rw [mem_shortMonomials_iff_length_le] at hμ
      rw [Finset.mem_product, mem_shortMonomials_iff_length_le, mem_shortMonomials_iff_length_le]
      have hl := ((hM B.toPlaces hA).2.2.2.1 p.1 p.2).1
      have a1 := len_ge_one hM hA p.1
      have a2 := len_ge_one hM hA p.2
      have e1 : Real.exp Y0 ≤ Real.exp Y1 := Real.exp_le_exp.mpr hY
      rw [hl] at hμ; push_cast at hμ
      have b1 : (len p.1 : ℝ) ≤ (len p.1 : ℝ) * len p.2 := le_mul_of_one_le_right (by positivity) (by exact_mod_cast a2)
      have b2 : (len p.2 : ℝ) ≤ (len p.1 : ℝ) * len p.2 := le_mul_of_one_le_left (by positivity) (by exact_mod_cast a1)
      constructor <;> linarith
    rw [Finset.sum_subset hsub]
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [hG]; simp only
      have a1 := Real.log_nonneg (by exact_mod_cast len_ge_one hM hA p.1 : (1:ℝ) ≤ len p.1)
      have a2 := Real.log_nonneg (by exact_mod_cast len_ge_one hM hA p.2 : (1:ℝ) ≤ len p.2)
      conv_lhs => rw [← hprod _ _ a1 a2]
      push_cast; ring
    · intro p _ hp
      rw [hG]; simp only
      have : Y0 < Real.log (len p.1) + Real.log (len p.2) := by
        rw [← log_len_add hM hA]
        by_contra h
        apply hp
        simp only [Finset.mem_biUnion, Finset.HasAntidiagonal.mem_antidiagonal]
        refine ⟨p.1 + p.2, ?_, rfl⟩
        rw [mem_shortMonomials_iff_length_le]
        have := (Real.log_le_iff_le_exp (by have := len_ge_one hM hA (p.1 + p.2); positivity)).mp (not_lt.mp h)
        exact this
      rw [hη _ this]; ring
  · intro μ _ μ' _ hne
    simp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p h1 h2
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at h1 h2
    exact hne (h1.symm.trans h2)

end ArtinGaloisProofs.CutoffOperatorEstimate
