import Gln.ArtinConjecture.GaloisFields.LFunctions.ExponentialFamilies.ExponentialSeries
set_option autoImplicit false
open MeasureTheory Complex Filter
open scoped ContDiff Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.MonomialIntegralShiftProof
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

variable {h : ℕ}

def InShiftedFrequencyCone (E4 : ℝ) (j : ℤ) (ℓ : ℝ) (w : LineParameters h) : Prop := ∃ a b, InFrequencyCone ℓ a ∧ IsFrequencyShift E4 j b ∧ w = a + b

section W
variable {B : Base} (W : TowerWithFamilies B) (i : W.Fam) (ψ : Fin h → Option B.Form) (u : ℂ)

def cl (y' : ℝ) : LineParameters h := (y' + W.ι i - u.re, fun _ => 2 * y' + 2 * W.ι i, 3 * y' + W.ι i)

def WeightedDirichletFactor (vdm : Bool) (j : ℤ) (e₄ : ℝ) (s : Pt h) : ℂ :=
  (((W.T i ^ e₄ : ℝ) : ℂ) ^ s.2.2 * vandermondeFactor vdm s * expFrequencyFactor j s) * DirichletFactorAtPoint W ψ s

def Mx (κ μ₁ μ₂ : B.P →₀ ℕ) (s : Pt h) : ℂ :=
  mono (Θs W ψ u s) κ * mono (Θφs W u s) μ₁ * mono (Θψs W ψ u s) μ₂

theorem isSummableExponentialFamily_Bs (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hAx : B.toPlaces.HasBoundedNormMultiplicity) (vdm : Bool) (j : ℤ) (e₄ : ℝ) (hτ : 0 < W.T i ^ e₄)
    (x₀ : ℝ) (hφ2 : Summable fun p => ‖sh W.φ ((x₀ / 2 : ℝ) : ℂ) p‖ ^ 2)
    (hg2 : ∀ a, Summable fun p => ‖sh (off W.S (dt B (ψ a))) ((x₀ / 2 : ℝ) : ℂ) p‖ ^ 2) :
    IsSummableExponentialFamily (WeightedDirichletFactor W i ψ vdm j e₄) {c | ∀ k, x₀ ≤ c.2.1 k} (fun w => w.1 = 0 ∧ InShiftedFrequencyCone (Real.log (W.T i ^ e₄)) j 0 w) :=
  (fam_shift vdm j _ hτ _).mul (fam_D W ψ hM hAx x₀ hφ2 hg2) fun b a hb ha =>
    ⟨by simp [hb.1, ha.1], a, b, ha.2, hb, add_comm _ _⟩

theorem isSummableExponentialFamily_Mx (hn : ∀ p : B.P, 2 ≤ nm p) (κ μ₁ μ₂ : B.P →₀ ℕ) (R : Set (LineParameters h)) :
    IsSummableExponentialFamily (Mx W ψ u κ μ₁ μ₂) R (InFrequencyCone (Real.log (len κ) + Real.log (len μ₁) + Real.log (len μ₂))) := by
  refine (((fam_mono W ψ u hn 1 1 κ R).mul (fam_mono W ψ u hn 1 0 μ₁ R) fun a b => inFrequencyCone_add).mul
    (fam_mono W ψ u hn 0 1 μ₂ R) fun a b => inFrequencyCone_add).congr fun s => ?_
  simp only [Mx, Θs, one_mul, zero_mul, add_zero, zero_add]
  rfl

theorem fam_X (hM : ArtinGalois.MeanValueSeriesProperties.Mono) (hAx : B.toPlaces.HasBoundedNormMultiplicity) (vdm : Bool) (j : ℤ) (e₄ : ℝ) (hτ : 0 < W.T i ^ e₄)
    (x₀ : ℝ) (hφ2 : Summable fun p => ‖sh W.φ ((x₀ / 2 : ℝ) : ℂ) p‖ ^ 2)
    (hg2 : ∀ a, Summable fun p => ‖sh (off W.S (dt B (ψ a))) ((x₀ / 2 : ℝ) : ℂ) p‖ ^ 2) (κ μ₁ μ₂ : B.P →₀ ℕ) :
    IsSummableExponentialFamily (fun s => WeightedDirichletFactor W i ψ vdm j e₄ s * Mx W ψ u κ μ₁ μ₂ s) {c | ∀ k, x₀ ≤ c.2.1 k}
      (InShiftedFrequencyCone (Real.log (W.T i ^ e₄)) j (Real.log (len (κ + μ₁ + μ₂)))) := by
  obtain ⟨hbar, -, -, hlen, -, -, -, -⟩ := hM B.toPlaces hAx
  have hn : ∀ p : B.P, 2 ≤ nm p := fun p => (hbar p).2.2.2
  have hl : Real.log (len (κ + μ₁ + μ₂)) = Real.log (len κ) + Real.log (len μ₁) + Real.log (len μ₂) := by
    have p0 : ∀ μ : B.P →₀ ℕ, (len μ : ℝ) ≠ 0 := fun μ => by have := (hlen μ 0).2.1; positivity
    rw [(hlen _ _).1, (hlen _ _).1, Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_ne_zero (p0 _) (p0 _)) (p0 _),
      Real.log_mul (p0 _) (p0 _)]
  rw [hl]
  refine (isSummableExponentialFamily_Bs W i ψ hM hAx vdm j e₄ hτ x₀ hφ2 hg2).mul (isSummableExponentialFamily_Mx W ψ u hn κ μ₁ μ₂ _) fun w m hw hm => ?_
  obtain ⟨-, a, b, ha, hb, rfl⟩ := hw
  refine ⟨a + m, b, by simpa using inFrequencyCone_add ha hm, hb, by abel⟩

theorem QG_eq_hat_mul_Bs (vdm : Bool) (η : Fin h → ℝ → ℂ) (j : ℤ) (y' e₄ : ℝ) (t : LineParameters h) :
    ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t = ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * (hat (ηlo W i) (ln (cl W i u y') t).1 *
      (∏ k, hat (η k) ((ln (cl W i u y') t).2.1 k)) * kk (ln (cl W i u y') t).2.2) *
        WeightedDirichletFactor W i ψ vdm j e₄ (ln (cl W i u y') t) := by
  have h1 : ArtinGalois.CoefficientwiseIntegralClaims.lυ W i y' u t = (ln (cl W i u y') t).1 := rfl
  have h2 : ArtinGalois.CoefficientwiseIntegralClaims.lz W i y' t = (ln (cl W i u y') t).2.1 := rfl
  have h3 : ArtinGalois.CoefficientwiseIntegralClaims.lα W i y' t = (ln (cl W i u y') t).2.2 := rfl
  simp only [ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight, h1, h2, h3, kz, WeightedDirichletFactor, vandermondeFactor, expFrequencyFactor, DirichletFactorAtPoint, Finset.prod_mul_distrib]
  ring

end W

theorem integral_hat_mul_family_eq_tsum {H r : ℕ} (ζ : ℝ → ℂ) (η : Fin h → ℝ → ℂ) (c : LineParameters h) (G : Pt h → ℂ) {N : Type} [Countable N]
    (cf : N → ℂ) (fr : N → LineParameters h) (hr : 2 ≤ r) (hζ : ContDiff ℝ ∞ ζ) (hζc : HasCompactSupport ζ)
    (hT : ∀ k, Test H r 1 (η k)) (hcz : ∀ k, 0 ≤ c.2.1 k ∧ c.2.1 k ≤ 1) (hcα : 0 < c.2.2)
    (hsum : Summable fun n => ‖cf n‖ * Real.exp (ex (fr n) c))
    (hG : ∀ t, G (ln c t) = ∑' n, cf n * E (fr n) (ln c t)) :
    ∫ t, ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * (hat ζ (ln c t).1 * (∏ k, hat (η k) ((ln c t).2.1 k)) *
      kk (ln c t).2.2) * G (ln c t) =
    ∑' n, cf n * ζ (fr n).1 * (∏ k, η k ((fr n).2.1 k)) * (η₀ (fr n).2.2 : ℂ) := by
  have hS := ArtinGalois.SelectionFamilyTruncation.selectN_holds H r h ζ η c.1 c.2.2 c.2.1 N cf (fun n => (fr n).1) (fun n => (fr n).2.2)
    (fun n => (fr n).2.1) hr hζ hζc hT hcz hcα hsum
  have e : ∀ t, ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * (hat ζ (ln c t).1 * (∏ k, hat (η k) ((ln c t).2.1 k)) *
      kk (ln c t).2.2) * G (ln c t) = ((2 * Real.pi : ℂ) ^ (h + 2))⁻¹ * (hat ζ ((c.1 : ℂ) + t.1 * I) *
      (∏ k, hat (η k) ((c.2.1 k : ℂ) + t.2.1 k * I)) * kk ((c.2.2 : ℂ) + t.2.2 * I) *
        ∑' n, cf n * exp (-(((fr n).1 : ℂ) * ((c.1 : ℂ) + t.1 * I)) - ∑ k, ((fr n).2.1 k : ℂ) * ((c.2.1 k : ℂ) + t.2.1 k * I) -
          ((fr n).2.2 : ℂ) * ((c.2.2 : ℂ) + t.2.2 * I))) := fun t => by
    rw [hG, mul_assoc]
    rfl
  simp_rw [e]
  rw [integral_const_mul, hS, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ (by
    exact_mod_cast (by positivity : (0 : ℝ) < 2 * Real.pi).ne')), one_mul]

end ArtinGaloisProofs.MonomialIntegralShiftProof
