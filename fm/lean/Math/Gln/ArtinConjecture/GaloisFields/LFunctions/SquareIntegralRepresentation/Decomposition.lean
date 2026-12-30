import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.Unfolding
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

theorem flat_decomp (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hPI : ArtinGalois.CoefficientwiseIntegralClaims.ProdInt) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hnm : ∀ p : B.P, 1 ≤ nm p)
    (hxs : ∀ p g, W.x i (bar p) g = conj (W.x i p g)) (hβs : ∀ p, β W c i e₂ (bar p) = star (β W c i e₂ p))
    (y' : ℝ) (u u' : ℂ) (L : ℝ) (hL : 1 ≤ L) (S S₂ : Finset (B.P →₀ ℕ)) (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L)
    (hS₂ : ∀ μ, μ ∈ S₂ ↔ (len μ : ℝ) ≤ L * L)
    (hFu : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) L)
    (hFu' : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u') (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u') L)
    (hFc : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t)) (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t)) L)
    (w : B.P → ℝ) (hw : Summable w)
    (hwb : ∀ t t' p, ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t p * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t') (bar p)‖ ≤ w p)
    (bigp : B.P → Prop) (TT : Finset (B.P →₀ ℕ))
    (hX : (side W i vdm ψ η j e₄ y' u).HasFactorAnalyticInputs volume bigp TT L) (hX' : (side W i vdm ψ η j e₄ y' u').HasFactorAnalyticInputs volume bigp TT L)
    (SY : Finset (B.P →₀ ℕ)) (hSY : ∀ μ ∉ SY, η₀ (Real.log (len μ / W.T i ^ e₃)) = 0)
    (hs : ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t = ηlo W i 0 * ss W.S vdm h ψ η j)
    (hs' : ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t = ηlo W i 0 * ss W.S vdm h ψ η j) (z : W.Pt i) :
    Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z =
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
        (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂)
        (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 1 1) z -
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
        (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
        (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 1 0) z -
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
        (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
        (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 1) z +
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
        (H0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (F1 B.toPlaces) d1 s0 s0)
        (b0 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 0) z := by
  set X := side W i vdm ψ η j e₄ y' u with hXdef
  set X' := side W i vdm ψ η j e₄ y' u' with hX'def
  set s := ηlo W i 0 * ss W.S vdm h ψ η j with hsdef
  have hl : ∀ p (z : W.Pt i), (fun p (z : W.Pt i) => W.x i p z.2 - β W c i e₂ p z) (bar p) z =
      conj ((fun p (z : W.Pt i) => W.x i p z.2 - β W c i e₂ p z) p z) := by
    intro p z
    simp only [map_sub, hxs, hβs]; rfl
  have hSb : ∀ μ ∈ S, monomialCompBar μ ∈ S := fun μ hμ => by rw [hS, len_mbar_eq]; exact (hS μ).1 hμ
  have hconj : conj (LineCoefficientwiseIntegral W c i vdm ψ η j e₂ e₄ u' z) = ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) volume
      (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t)) (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t)) z := by
    unfold LineCoefficientwiseIntegral
    rw [V0_eq_quadraticExpSeries]
    exact conj_intS hMexp _ hl volume _ _ S (mom_QG_eq_zero_of_notMem W i vdm ψ η j e₄ u' L S hFu' hS) hSb z
  obtain ⟨hFD, hprod⟩ := hPI B.toPlaces hPax (W.Pt i) (LineParameters h) (LineParameters h) volume volume
    (fun p (z : W.Pt i) => W.x i p z.2 - β W c i e₂ p z) (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u)
    (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t)) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t))
    w L L hL hL hFu hFc hw hwb
  have hP : LineCoefficientwiseIntegral W c i vdm ψ η j e₂ e₄ u z * conj (LineCoefficientwiseIntegral W c i vdm ψ η j e₂ e₄ u' z) =
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
        (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t.1 * conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t.2) *
          D (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2)))
        (fun t => ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1 + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2)) z := by
    rw [hconj]
    have := congrFun hprod z
    simpa [LineCoefficientwiseIntegral, V0_eq_quadraticExpSeries] using this
  have hsep : ∀ t : LineParameters h × LineParameters h, FlatPairingOnBaseLines W i ψ e₃ u u' t = separatedWeightInitialLines X X' (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂ t := by
    intro t
    unfold FlatPairingOnBaseLines separatedWeightInitialLines
    exact flatPairing_sep _ SY hSY _ _ _ _ _ _
  have hGflat : (fun t : LineParameters h × LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t.1 *
      conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t.2) * FlatPairingOnBaseLines W i ψ e₃ u u' t) =
      H0 X X' (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂ := by
    funext t; rw [hsep]; rfl
  have hb11 : (fun t : LineParameters h × LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1 + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2)) = b0 X X' 1 1 := by
    funext t p; simp [b0, hXdef, hX'def, side]
  have hM0 : ∀ μ ∉ S₂, monomialMoment (volume.prod volume) (H0 X X' (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂) (b0 X X' 1 1) μ = 0 := by
    intro μ hμ
    rw [M0_eq]
    refine sourceBilinearIntegral_zeroκ hMexp hnm volume volume X X' bigp TT L hX hX' _ _ _ _ 1 1 (by linarith) _ _ _ ?_
    rw [hS₂] at hμ; push Not at hμ; exact hμ
  have hI2 : ∀ μ, Integrable (fun t => H0 X X' (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂ t * mono (b0 X X' 1 1 t) μ)
      (volume.prod volume) := by
    intro μ
    refine (sourceBilinearIntegral_exp hMexp volume volume X X' bigp TT L hX hX' (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂ 1 1 0 0 μ).1.congr
      (Filter.Eventually.of_forall fun t => ?_)
    simp only [mono_zero, mul_one, H0]
  have htail := intS_sub_weight (V0 W c i e₂) (volume.prod volume)
    (fun t => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t.1 * conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t.2) *
      D (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2)))
    (H0 X X' (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂) (b0 X X' 1 1) S₂
    (fun μ hμ => by
      rw [← hb11]
      apply hFD.2.2.2
      rw [hS₂] at hμ; push Not at hμ; exact hμ) hM0
    (fun μ => by rw [← hb11]; exact fam_int hFD μ) hI2 z
  rw [flat_unfold]
  have hG' : (fun t : LineParameters h × LineParameters h => ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t.1 * conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t.2) *
      (D (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2)) - FlatPairingOnBaseLines W i ψ e₃ u u' t)) =
      fun t => (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t.1 * conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t.2) *
        D (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t.1) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t.2))) - H0 X X' (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂ t := by
    funext t; rw [← hGflat]; ring
  rw [hG', hb11, htail, ← hb11, ← hP, K2_eq W c i vdm ψ η j e₂ e₄ y' u u' L S hFu hS z,
    third_kind_term_eq W c i vdm ψ η j e₂ e₄ y' u u' L S hFc hS z, fourth_kind_term_eq_integral_mul_conj W c i vdm ψ η j e₂ e₄ y' u u' z, ← hconj, hs, hs']
  rw [hsdef]
  simp only [map_sub, map_mul]
  ring

end world
end ArtinGaloisProofs.A6Flat
