import Gln.ArtinConjecture.GaloisFields.LFunctions.SquareIntegralRepresentation.MeanExpansion
set_option autoImplicit false
set_option maxHeartbeats 800000
open MeasureTheory Complex Filter
open scoped Classical ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.A6Flat
open ArtinGalois.AW ArtinGalois.AW.Places ArtinGalois.AW.TowerWithFamilies ArtinGalois.A6 ArtinGalois.LabelledConfigurationBounds ArtinGalois.A9 ArtinGalois.HankelTransformContinuation

set_option linter.unusedSectionVars false

theorem mul_four_double_sums_eq_double_sum {α β : Type} (s : Finset α) (s' : Finset β) (c₀ c₁ c₂ c₃ : ℂ) (g₁ g₂ g₃ g₄ : α → β → ℂ) :
    c₀ * (c₁ * (∑ a ∈ s, ∑ b ∈ s', g₁ a b) - c₂ * (∑ a ∈ s, ∑ b ∈ s', g₂ a b) - c₃ * (∑ a ∈ s, ∑ b ∈ s', g₃ a b) +
      ∑ a ∈ s, ∑ b ∈ s', g₄ a b) =
    ∑ a ∈ s, ∑ b ∈ s', c₀ * (c₁ * g₁ a b - c₂ * g₂ a b - c₃ * g₃ a b + g₄ a b) := by
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]

theorem D_zero {B : Base} (a : B.P → ℂ) : D 0 a = 1 := by
  simp [D, pr]

section world
variable {B : Base} (W : TowerWithFamilies B) (c : Consts) (i : W.Fam) (vdm : Bool) {h : ℕ} (ψ : Fin h → Option B.Form)
  (η : Fin h → ℝ → ℂ) (j : ℤ) (e₂ e₃ e₄ : ℝ)

theorem term_eq (SY : Finset (B.P →₀ ℕ)) (hSY : ∀ μ ∉ SY, η₀ (Real.log (len μ / W.T i ^ e₃)) = 0)
    (y' : ℝ) (u u' : ℂ) (f : W.Pt i → ℂ) (Θ₀ : B.P → ℂ) (ν₁ ν₂ : B.P →₀ ℕ) (t : LineParameters h × LineParameters h) :
    ∑ q : Fin 4, (termKindData SY (W.T i ^ e₃) q).sg * TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t =
      ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u t.1 * conj (ArtinGalois.CoefficientwiseIntegralClaims.ParametricLineWeight W i vdm ψ η j y' e₄ u' t.2) *
        (ArtinGalois.CoefficientwiseIntegralClaims.FlatPairing W i ψ y' e₃ u u' t.1 t.2 *
            (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) ν₁ * conj (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) ν₂)) *
            D (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2)) Θ₀ *
            W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2))) -
          (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) ν₁ * conj (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) ν₂)) *
            D (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1) Θ₀ * W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1) -
          (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) ν₁ * conj (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) ν₂)) *
            D (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2)) Θ₀ *
            W.mean i (Ftf W c i e₂ f ν₁ ν₂) (Θ₀ + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2)) +
          (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u t.1) ν₁ * conj (mono (ArtinGalois.MonomialIntegralShift.φp W i y' u' t.2) ν₂)) *
            W.mean i (Ftf W c i e₂ f ν₁ ν₂) Θ₀) := by
  have hb11 : b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 1 1 t =
      ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) := by
    funext p; simp [b1, side]
  have hb10 : b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 1 0 t = ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 := by
    funext p; simp [b1, side]
  have hb01 : b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 1 t = st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) := by
    funext p; simp [b1, side]
  have hb00 : b1 (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') 0 0 t = 0 := by
    funext p; simp [b1]
  have hsep : separatedWeightShiftedLines (side W i vdm ψ η j e₄ y' u) (side W i vdm ψ η j e₄ y' u') (dF SY) (fourfoldCutoffWeight (W.T i ^ e₃)) dS₁ dS₂ t =
      ArtinGalois.CoefficientwiseIntegralClaims.FlatPairing W i ψ y' e₃ u u' t.1 t.2 := by
    unfold separatedWeightShiftedLines ArtinGalois.CoefficientwiseIntegralClaims.FlatPairing
    exact (flatPairing_sep _ SY hSY _ _ _ _ _ _).symm
  have hsep1 : ∀ (X X' : Side B.toPlaces (LineParameters h)), separatedWeightShiftedLines X X' (F1 B.toPlaces) d1 s0 s0 t = 1 := by
    intro X X'; unfold separatedWeightShiftedLines; exact separatedWeight_one _ _ _ _ _ _
  rw [Fin.sum_univ_four]
  simp only [termKindData, TermOnShiftedLines, ProductMonomialIntegrand, hb11, hb10, hb01, hb00, hsep, hsep1, D_zero, add_zero]
  simp only [side, map_mul]
  ring

theorem rightSide_term_pointwise (hMeanStatement : ArtinGalois.MeanValueSeriesProperties.Mean) (hPax : B.toPlaces.HasBoundedNormMultiplicity) (hA3 : W.A3 c) (o : W.Ω i)
    (hmean : ∀ (F : W.Pt i → ℂ) a, W.mean i F a = W.placewiseMean i (fun g => F (o, g)) a)
    (hn : ∀ p : B.P, 2 ≤ nm p) (P₀ : Finset B.P)
    (hP₀ : ∀ p, p ∈ P₀ ↔ W.X i ^ (1 / 2 : ℝ) < nm p ∧ (nm p : ℝ) ≤ W.X i ^ c.A)
    (f : W.Pt i → ℂ) (l : ℝ) (hl : 1 ≤ l) (Lb : ℝ) (hLb : 1 ≤ Lb)
    (hFt : ∀ ν₁ ν₂, (fun g => Ftf W c i e₂ f ν₁ ν₂ (o, g)) ∈ W.LenK i (l * (Lb ^ dg ν₁ * Lb ^ dg ν₂)))
    (SY : Finset (B.P →₀ ℕ)) (hSY : ∀ μ ∉ SY, η₀ (Real.log (len μ / W.T i ^ e₃)) = 0)
    (y' : ℝ) (u u' : ℂ) (Θ₀ : B.P → ℂ) (t : LineParameters h × LineParameters h) (k k' : ℕ) (M Ka : ℝ)
    (hΘ₀ : ∀ p, ‖Θ₀ p‖ ≤ M * (nm p : ℝ) ^ (-c.ϑ / 2))
    (ha : ∀ p, ‖ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p‖ ≤ Ka * (nm p : ℝ) ^ (-c.ϑ / 2))
    (ha' : ∀ p, ‖st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) p‖ ≤ Ka * (nm p : ℝ) ^ (-c.ϑ / 2)) :
    (-1) ^ (k + k') / ((k.factorial : ℂ) * k'.factorial) *
      ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm W c i vdm ψ η j y' e₂ e₃ e₄ u u' f Θ₀ k k' t =
    ∑ ν₁ ∈ P₀.finsuppAntidiag k, ∑ ν₂ ∈ P₀.finsuppAntidiag k', ∑ q : Fin 4,
      (termKindData SY (W.T i ^ e₃) q).sg * TermOnShiftedLines W c i vdm ψ η j e₂ e₄ y' u u' f Θ₀ (termKindData SY (W.T i ^ e₃) q) ν₁ ν₂ t := by
  have key := fun x M' hx => mean_expand W c i e₂ hMeanStatement hPax hA3 o hmean hn P₀ hP₀ f l hl Lb hLb hFt y' u u' t k k' x M' hx
  have b1 : ∀ p, ‖(Θ₀ + (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2))) p‖ ≤
      (M + (Ka + Ka)) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro p
    simp only [Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    have := (norm_add_le (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1 p) (st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2) p))
    nlinarith [hΘ₀ p, ha p, ha' p]
  have b2 : ∀ p, ‖(Θ₀ + ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u t.1) p‖ ≤ (M + Ka) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro p
    simp only [Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    nlinarith [hΘ₀ p, ha p]
  have b3 : ∀ p, ‖(Θ₀ + st (ArtinGalois.CoefficientwiseIntegralClaims.Θ W i ψ y' u' t.2)) p‖ ≤ (M + Ka) * (nm p : ℝ) ^ (-c.ϑ / 2) := by
    intro p
    simp only [Pi.add_apply]
    refine (norm_add_le _ _).trans ?_
    nlinarith [hΘ₀ p, ha' p]
  unfold ArtinGalois.CoefficientwiseIntegralClaims.flatBracketTerm
  simp only []
  rw [show ∀ (A Bq Dfl D₁ D₂ D₃ m₁ m₂ m₃ m₄ cf : ℂ), cf * (A * Bq * (Dfl * D₁ * m₁ - D₂ * m₂ - D₃ * m₃ + m₄)) =
      A * Bq * (Dfl * D₁ * (cf * m₁) - D₂ * (cf * m₂) - D₃ * (cf * m₃) + cf * m₄) by intros; ring]
  rw [key _ _ b1, key _ _ b2, key _ _ b3, key _ _ hΘ₀, mul_four_double_sums_eq_double_sum]
  refine Finset.sum_congr rfl fun ν₁ _ => Finset.sum_congr rfl fun ν₂ _ => ?_
  rw [term_eq W c i vdm ψ η j e₂ e₃ e₄ SY hSY]
  ring

end world
end ArtinGaloisProofs.A6Flat
