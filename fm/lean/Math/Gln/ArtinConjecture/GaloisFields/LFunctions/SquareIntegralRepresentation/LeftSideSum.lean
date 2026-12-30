import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.LeftSideMembership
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

theorem lhs_eq (hMI : ArtinGalois.CoefficientwiseIntegralClaims.MeanInt) (hMexp : ArtinGalois.MeanValueSeriesProperties.FormalExponentialProperties) (hPI : ArtinGalois.CoefficientwiseIntegralClaims.ProdInt) (hPoly : ArtinGalois.MeanValueSeriesProperties.Poly)
    (hMeanStatement : ArtinGalois.MeanValueSeriesProperties.Mean) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hW : W.Ax c) (o : W.Ω i)
    (hmean : ∀ (F : W.Pt i → ℂ) a, W.mean i F a = W.placewiseMean i (fun g => F (o, g)) a)
    (Y : Set (Option B.Form)) (hY : IsFormClass₂ B c.R Y) (hψ : ∀ a, ψ a ∈ Y)
    (hn : ∀ p : B.P, 2 ≤ nm p) (hnm : ∀ p : B.P, 1 ≤ nm p) (hι : 0 < W.ι i) (hϑ : 0 ≤ c.ϑ) (K : ℝ) (hK : 0 ≤ K)
    (hFb : ∀ p, PlaceDataMajorant W ψ p ≤ K * (nm p : ℝ) ^ (-c.ϑ))
    (hxs : ∀ p g, W.x i (bar p) g = conj (W.x i p g)) (hβs : ∀ p, β W c i e₂ (bar p) = star (β W c i e₂ p))
    (Lb : ℝ) (hLb : 1 ≤ Lb) (hβL : ∀ p, β W c i e₂ p ∈ W.Len i Lb)
    (y' : ℝ) (hy : 0 ≤ y') (u u' : ℂ) (L : ℝ) (hL : 1 ≤ L) (S S₂ : Finset (B.P →₀ ℕ))
    (hS : ∀ μ, μ ∈ S ↔ (len μ : ℝ) ≤ L) (hS₂ : ∀ μ, μ ∈ S₂ ↔ (len μ : ℝ) ≤ L * L)
    (hFu : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u) (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u) L)
    (hFu' : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u') (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u') L)
    (hFc : ArtinGalois.CoefficientwiseIntegralClaims.Fam volume (fun t => conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t)) (fun t => st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t)) L)
    (w : B.P → ℝ) (hw : Summable w)
    (hwb : ∀ t t' p, ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u t p * st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ 0 u' t') (bar p)‖ ≤ w p)
    (TT : Finset (B.P →₀ ℕ)) (hTT : ∀ ν ∈ TT, dg ν ≤ 2 * c.A)
    (hX : (side W i vdm ψ η j e₄ y' u).HasFactorAnalyticInputs volume (fun p => W.X i ^ (1 / 2 : ℝ) < nm p) TT L)
    (hX' : (side W i vdm ψ η j e₄ y' u').HasFactorAnalyticInputs volume (fun p => W.X i ^ (1 / 2 : ℝ) < nm p) TT L)
    (SY : Finset (B.P →₀ ℕ)) (hSY : ∀ μ ∉ SY, η₀ (Real.log (len μ / W.T i ^ e₃)) = 0)
    (hs : ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u t = ηlo W i 0 * ss W.S vdm h ψ η j)
    (hs' : ∫ t, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j 0 e₄ u' t = ηlo W i 0 * ss W.S vdm h ψ η j)
    (f : W.Pt i → ℂ) (l : ℝ) (hl : 1 ≤ l) (hf : f ∈ W.Len i l)
    (Θ₀ : B.P → ℂ) (M : ℝ) (hΘ : ∀ p, ‖Θ₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    (hΘs : Summable fun p => ‖sh Θ₀ (y' + W.ι i / 2 : ℝ) p‖ ^ 2) :
    W.mean i (fun z => f z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z) Θ₀ =
      ∑ q : Fin 4, (termKindData SY (W.T i ^ e₃) q).sg * ∑ ν₁ ∈ TT, ∑ ν₂ ∈ TT,
        ((termKindData SY (W.T i ^ e₃) q).l₁ ^ dg ν₁ * (termKindData SY (W.T i ^ e₃) q).l₂ ^ dg ν₂) *
          ∫ t, TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t ∂(volume.prod volume) := by
  have hA3 := hW.a3
  set Yv := W.T i ^ e₃ with hYv
  set X := side W i vdm ψ η j e₄ y' u with hXd
  set X' := side W i vdm ψ η j e₄ y' u' with hX'd
  set bigp : B.P → Prop := fun p => W.X i ^ (1 / 2 : ℝ) < nm p with hbigp
  have hdec : ∀ z, Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z = ∑ q : Fin 4, (termKindData SY Yv q).sg *
      ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
        (H0 X X' (termKindData SY Yv q).Fs (termKindData SY Yv q).d (termKindData SY Yv q).s₁ (termKindData SY Yv q).s₂)
        (b0 X X' (termKindData SY Yv q).l₁ (termKindData SY Yv q).l₂) z := by
    intro z
    rw [flat_decomp W c i vdm ψ η j e₂ e₃ e₄ hMexp hPI hPax hnm hxs hβs y' u u' L hL S S₂ hS hS₂ hFu hFu' hFc w hw hwb
      bigp TT hX hX' SY hSY hs hs' z, Fin.sum_univ_four]
    simp only [termKindData]; ring
  have hbb : ∀ (z : W.Pt i) p, β W c i e₂ (bar p) z = conj (β W c i e₂ p z) := fun z p => congrFun (hβs p) z
  have norms_le_uniformBound : ∀ (z : W.Pt i) p, β W c i e₂ p z ≠ 0 → bigp p := by
    intro z p hp
    by_contra hc
    exact hp (by unfold β; rw [if_neg hc])
  have htr : ∀ (q : Fin 4) (z : W.Pt i), ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (V0 W c i e₂) (volume.prod volume)
      (H0 X X' (termKindData SY Yv q).Fs (termKindData SY Yv q).d (termKindData SY Yv q).s₁ (termKindData SY Yv q).s₂)
      (b0 X X' (termKindData SY Yv q).l₁ (termKindData SY Yv q).l₂) z =
      ∑ ν₁ ∈ TT, ∑ ν₂ ∈ TT, cf (β W c i e₂) z (termKindData SY Yv q).l₁ (termKindData SY Yv q).l₂ ν₁ ν₂ *
        ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2) (volume.prod volume)
          (ProductMonomialIntegrand X X' (termKindData SY Yv q).Fs (termKindData SY Yv q).d (termKindData SY Yv q).s₁ (termKindData SY Yv q).s₂ ν₁ ν₂)
          (b1 X X' (termKindData SY Yv q).l₁ (termKindData SY Yv q).l₂) z := fun q z =>
    transfer hMexp hnm volume volume X X' bigp TT L hX hX' _ _ _ _ _ _ hL S S₂ hS hS₂
      (fun p (z : W.Pt i) => W.x i p z.2) (β W c i e₂) z (hbb z) (norms_le_uniformBound z)
  set IS : Fin 4 × ((B.P →₀ ℕ) × (B.P →₀ ℕ)) → W.Pt i → ℂ := fun x =>
    ArtinGalois.CoefficientwiseIntegralClaims.coefficientwiseIntegral (QuadraticExpSeries fun p (z : W.Pt i) => W.x i p z.2) (volume.prod volume)
      (ProductMonomialIntegrand X X' (termKindData SY Yv x.1).Fs (termKindData SY Yv x.1).d (termKindData SY Yv x.1).s₁ (termKindData SY Yv x.1).s₂ x.2.1 x.2.2)
      (b1 X X' (termKindData SY Yv x.1).l₁ (termKindData SY Yv x.1).l₂) with hIS
  set C : Fin 4 × ((B.P →₀ ℕ) × (B.P →₀ ℕ)) → ℂ := fun x =>
    (termKindData SY Yv x.1).sg * ((termKindData SY Yv x.1).l₁ ^ dg x.2.1 * (termKindData SY Yv x.1).l₂ ^ dg x.2.2) with hC
  have hpt : ∀ z, f z * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' z =
      ∑ x ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (TT ×ˢ TT), C x * (Ftf W c i e₂ f x.2.1 x.2.2 z * IS x z) := by
    intro z
    rw [hdec, Finset.sum_product]
    simp only [htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun ν₁ _ => Finset.sum_congr rfl fun ν₂ _ => ?_
    simp only [hC, hIS, cf, Ftf]
    ring
  have hslice : (fun g => f (o, g) * Flat W c i vdm ψ η j e₂ e₃ e₄ u u' (o, g)) =
      ∑ x ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (TT ×ˢ TT),
        C x • fun g => Ftf W c i e₂ f x.2.1 x.2.2 (o, g) * IS x (o, g) := by
    funext g
    rw [hpt, Finset.sum_apply]
    rfl
  have hFt : ∀ ν₁ ν₂, (fun g => Ftf W c i e₂ f ν₁ ν₂ (o, g)) ∈ W.LenK i (l * (Lb ^ dg ν₁ * Lb ^ dg ν₂)) :=
    fun ν₁ ν₂ => Ftf_mem W c i e₂ hPoly hPax hA3 Lb hLb hβL f l hf ν₁ ν₂ o
  have hbigTT : ∀ ν ∈ TT, ∀ p ∈ ν.support, bigp p := hX.big
  have hz : ∀ x ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (TT ×ˢ TT), ∀ κ ∉ S₂, monomialMoment (volume.prod volume)
      (ProductMonomialIntegrand X X' (termKindData SY Yv x.1).Fs (termKindData SY Yv x.1).d (termKindData SY Yv x.1).s₁ (termKindData SY Yv x.1).s₂ x.2.1 x.2.2)
      (b1 X X' (termKindData SY Yv x.1).l₁ (termKindData SY Yv x.1).l₂) κ = 0 := by
    intro x hx
    simp only [Finset.mem_product] at hx
    exact (fam_tgt W c i vdm ψ η j e₄ hMexp hnm hn hι.le hϑ K hK hFb y' hy u u' bigp TT L hL hX hX' S₂ hS₂
      _ _ _ _ _ _ (norm_termKindData_fst_le_one SY Yv x.1) (norm_termKindData_snd_le_one SY Yv x.1) x.2.1 x.2.2 (hbigTT _ hx.2.1) (hbigTT _ hx.2.2)).2
  have hlc : 1 ≤ l * (Lb ^ (2 * c.A) * Lb ^ (2 * c.A)) * (L * L) :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hl
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLb) (one_le_pow₀ hLb))) (one_le_mul_of_one_le_of_one_le hL hL)
  have hmem : ∀ x ∈ (Finset.univ : Finset (Fin 4)) ×ˢ (TT ×ˢ TT),
      (fun g => Ftf W c i e₂ f x.2.1 x.2.2 (o, g) * IS x (o, g)) ∈
        W.LenK i (l * (Lb ^ (2 * c.A) * Lb ^ (2 * c.A)) * (L * L)) := by
    intro x hx
    have hx' := hx
    simp only [Finset.mem_product] at hx'
    have h1 : (fun g => Ftf W c i e₂ f x.2.1 x.2.2 (o, g)) ∈ W.LenK i (l * (Lb ^ (2 * c.A) * Lb ^ (2 * c.A))) := by
      refine ((hPoly B c W hPax hA3).2 i).1 ?_ (hFt x.2.1 x.2.2)
      have e1 := pow_le_pow_right₀ hLb (hTT _ hx'.2.1)
      have e2 := pow_le_pow_right₀ hLb (hTT _ hx'.2.2)
      have p1 : 0 ≤ Lb ^ dg x.2.1 := by positivity
      have p2 : 0 ≤ Lb ^ dg x.2.2 := by positivity
      have : Lb ^ dg x.2.1 * Lb ^ dg x.2.2 ≤ Lb ^ (2 * c.A) * Lb ^ (2 * c.A) := mul_le_mul e1 e2 p2 (by positivity)
      nlinarith
    have h2 : (fun g => IS x (o, g)) ∈ W.LenK i (L * L) :=
      intS_slice_mem_lenK W c i hPoly hPax hA3 o (volume.prod volume) _ _ S₂ (L * L) (fun μ hμ => (hS₂ μ).1 hμ)
        (hz x hx) (fun t p hp => b1_off W i vdm ψ η j e₄ y' u u' _ _ t p hp)
    exact (((hPoly B c W hPax hA3).2 i).2.2.2.1 _ _ h1).2.2.2.2 _ _ h2
  rw [hmean, hslice, meanK_sum_smul₂ W c i hMeanStatement hPax hA3 _ hlc _ _ _ hmem Θ₀ M hΘ, Finset.sum_product]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Finset.sum_product, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₁ h₁ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ν₂ h₂ => ?_
  have hl' : 1 ≤ l * (Lb ^ dg ν₁ * Lb ^ dg ν₂) :=
    one_le_mul_of_one_le_of_one_le hl (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hLb) (one_le_pow₀ hLb))
  rw [(termwise_mean_integral W c i vdm ψ η j e₂ e₄ hMI hMexp hPax hA3 o hmean hW Y hY hψ hn hnm hι hϑ K hK hFb y' hy u u'
    bigp TT L hL hX hX' S₂ hS₂ (termKindData SY Yv q) (norm_termKindData_fst_le_one SY Yv q) (norm_termKindData_snd_le_one SY Yv q) ν₁ ν₂ (hbigTT _ h₁) (hbigTT _ h₂)
    Θ₀ M hΘ hΘs f _ hl' (hFt ν₁ ν₂)).2]
  simp only [hC]
  ring

end world
end ArtinGaloisProofs.A6Flat
