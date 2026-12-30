import Gln.ArtinConjecture.GaloisFields.LFunctions.ConfigurationMean.InnerIntegral
set_option autoImplicit false
open MeasureTheory Complex Polynomial
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.NonemptyConfigurationTerms
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation ArtinGalois.BadPairingLineShift

section
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam)

def OuterVariableFactor (h : ℕ) (y' e₄ : ℝ) (u : ℂ) (o : ℝ × ℝ) : ℂ :=
  ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * hat (ηlo W i) (((y' + W.ι i - u.re : ℝ) : ℂ) + o.1 * I) *
    ((W.T i ^ e₄ : ℝ) : ℂ) ^ (((3 * y' + W.ι i : ℝ) : ℂ) + o.2 * I) * kk (((3 * y' + W.ι i : ℝ) : ℂ) + o.2 * I)

theorem bracketTerm_eq_integral (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (y' e₂ e₃ e₄ : ℝ)
    (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (k k' : ℕ) (t : LineParameters h × LineParameters h) :
    ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t =
      (OuterVariableFactor W i h y' e₄ u (t.1.1, t.1.2.2) * conj (OuterVariableFactor W i h y' e₄ u' (t.2.1, t.2.2.2))) *
      (kz vdm η j (ln (2 * y' + 2 * W.ι i) t.1.2.1) * conj (kz vdm η j (ln (2 * y' + 2 * W.ι i) t.2.2.1)) *
        ReducedBracket₂ W c i ψ y' e₂ e₃ u u' f Θ₀ k k' t) := by
  have hz : ∀ s : LineParameters h, ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' s = ln (2 * y' + 2 * W.ι i) s.2.1 := fun s => by
    funext a; simp [ArtinGalois.CoefficientwiseIntegralClaims.lz, ln]
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm, ReducedBracket₂, ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight, OuterVariableFactor, ArtinGalois.CoefficientwiseIntegralClaims.lυ, ArtinGalois.CoefficientwiseIntegralClaims.lα, hz, map_mul]
  ring

theorem im_verticalLine {h : ℕ} (b : ℝ) (s : Fin h → ℝ) : (fun a => (ln b s a).im) = s := by
  funext a; simp [ln]

theorem neg_im_ln_neg {h : ℕ} (b : ℝ) (s : Fin h → ℝ) : (fun a => -(ln b (-s) a).im) = s := by
  funext a; simp [ln]

theorem bracketTerm_bound (hD : TwoBlockContourShift) {h d r : ℕ} {C : ℝ} (hC0 : 0 ≤ C) (hCr : C + 2 ≤ r) : ∃ KD : ℝ, 0 ≤ KD ∧
    ∀ {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) (ψ : Fin h → Option B.Form) (η : Fin h → ℝ → ℂ) (j : ℤ) (y' e₂ e₃ e₄ : ℝ) (u u' : ℂ)
    (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (k k' : ℕ) (a M : ℝ),
    (vdm = false → d = 0) → 0 ≤ a → a ≤ 2 * y' + 2 * W.ι i → 2 * y' + 2 * W.ι i ≤ 1 → 0 ≤ j → 0 ≤ M →
    (∀ k, Test h r 1 (η k)) →
    Integrable (ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k') →
    Integrable (fun o : ℝ × ℝ => ‖OuterVariableFactor W i h y' e₄ u o‖ * (1 + |o.1|) ^ C) →
    Integrable (fun o : ℝ × ℝ => ‖OuterVariableFactor W i h y' e₄ u' o‖ * (1 + |o.1|) ^ C) →
    (∀ υ₁ α₁ υ₂ α₂ : ℝ, ∃ p₁ p₂ : ℂ[X], p₁.Monic ∧ p₁.natDegree = d ∧ p₂.Monic ∧ p₂.natDegree = d ∧
      Moves a (2 * y' + 2 * W.ι i) (M * ((1 + |υ₁|) * (1 + |υ₂|)) ^ C) C p₁ p₂
        (fun z z' => ReducedBracket₂ W c i ψ y' e₂ e₃ u u' f Θ₀ k k' ((υ₁, fun a => (z a).im, α₁), (υ₂, fun a => -(z' a).im, α₂)))) →
    ‖∫ t, ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t‖ ≤
      KD * M * Real.exp (2 * (a * j * h + (2 * y' + 2 * W.ι i - a) * j * d)) *
        ((∫ o : ℝ × ℝ, ‖OuterVariableFactor W i h y' e₄ u o‖ * (1 + |o.1|) ^ C) * ∫ o : ℝ × ℝ, ‖OuterVariableFactor W i h y' e₄ u' o‖ * (1 + |o.1|) ^ C) := by
  obtain ⟨K, hK⟩ := inner_bound hD h d r C hC0 hCr
  refine ⟨max K 0, le_max_right _ _, fun W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' a M hv ha hab hb hj hM hη hint h1 h2 hMv => ?_⟩
  set b := 2 * y' + 2 * W.ι i with hbdef
  set E := Real.exp (2 * (a * j * h + (b - a) * j * d)) with hE
  set g₁ := fun o : ℝ × ℝ => ‖OuterVariableFactor W i h y' e₄ u o‖ * (1 + |o.1|) ^ C
  set g₂ := fun o : ℝ × ℝ => ‖OuterVariableFactor W i h y' e₄ u' o‖ * (1 + |o.1|) ^ C
  have hsplit := split_bound (ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k')
    (fun o => OuterVariableFactor W i h y' e₄ u o.1 * conj (OuterVariableFactor W i h y' e₄ u' o.2))
    (fun o zz => kz vdm η j (ln b zz.1) * conj (kz vdm η j (ln b zz.2)) *
      ReducedBracket₂ W c i ψ y' e₂ e₃ u u' f Θ₀ k k' ((o.1.1, zz.1, o.1.2), (o.2.1, zz.2, o.2.2)))
    (fun o => max K 0 * (M * ((1 + |o.1.1|) * (1 + |o.2.1|)) ^ C) * E)
    (fun t => by rw [bracketTerm_eq_integral]) hint ?_ ?_
  · refine hsplit.trans (le_of_eq ?_)
    have hfac : (fun o : (ℝ × ℝ) × (ℝ × ℝ) => ‖OuterVariableFactor W i h y' e₄ u o.1 * conj (OuterVariableFactor W i h y' e₄ u' o.2)‖ *
        (max K 0 * (M * ((1 + |o.1.1|) * (1 + |o.2.1|)) ^ C) * E)) =
        fun o => (max K 0 * M * E) * (g₁ o.1 * g₂ o.2) := by
      funext o
      simp only [g₁, g₂, norm_mul, Complex.norm_conj]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      ring
    rw [hfac, integral_const_mul]
    have := integral_prod_mul (μ := (volume : Measure (ℝ × ℝ))) (ν := (volume : Measure (ℝ × ℝ)))
      (fun o => (g₁ o : ℝ)) (fun o => (g₂ o : ℝ))
    rw [Measure.volume_eq_prod, this]
  · intro o
    obtain ⟨p₁, p₂, hp₁, hd₁, hp₂, hd₂, hmv⟩ := hMv o.1.1 o.1.2 o.2.1 o.2.2
    have := hK vdm a b (M * ((1 + |o.1.1|) * (1 + |o.2.1|)) ^ C) j p₁ p₂ η _ hv ha hab hb hj hp₁ hd₁ hp₂ hd₂ hη hmv
    refine le_of_eq_of_le ?_ (this.trans ?_)
    · congr 2; funext zz; simp only [im_verticalLine, neg_im_ln_neg]
    · rw [← hE]
      have h0 : 0 ≤ M * ((1 + |o.1.1|) * (1 + |o.2.1|)) ^ C := by positivity
      have := le_max_left K 0
      have hE0 : 0 ≤ E := Real.exp_nonneg _
      nlinarith [mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right this h0) hE0]
  · have hfac : (fun o : (ℝ × ℝ) × (ℝ × ℝ) => ‖OuterVariableFactor W i h y' e₄ u o.1 * conj (OuterVariableFactor W i h y' e₄ u' o.2)‖ *
        (max K 0 * (M * ((1 + |o.1.1|) * (1 + |o.2.1|)) ^ C) * E)) =
        fun o => (max K 0 * M * E) * (g₁ o.1 * g₂ o.2) := by
      funext o
      simp only [g₁, g₂, norm_mul, Complex.norm_conj]
      rw [Real.mul_rpow (by positivity) (by positivity)]
      ring
    rw [hfac]
    refine Integrable.const_mul ?_ _
    rw [Measure.volume_eq_prod]
    exact h1.mul_prod h2
end

end ArtinGaloisProofs.NonemptyConfigurationTerms
