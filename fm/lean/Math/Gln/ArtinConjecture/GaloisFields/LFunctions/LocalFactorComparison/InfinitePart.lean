import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactorComparison.LocalProduct
set_option autoImplicit false
noncomputable section
namespace ArtinGaloisProofs.LocalFactorComparisonTwist
open Complex ArtinGalois.Par NumberField
open scoped Classical

variable {F : Type} [Field F] [NumberField F]

def InfiniteComparisonFactor (φ ψ : Fam F) (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ)
    (w : InfinitePlace F) (s : ℂ) : ℂ :=
  if h : w.IsReal then
    epsilonReal (tensorReal (φ.re w h) {(.inl (e w h, 0), 0)}) * invLFactorReal (tensorReal (φ.re w h) {(.inl (e w h, 0), 0)}) s *
      invLFactorReal (dualReal (tensorReal (ψ.re w h) {(.inl (e w h, 0), 0)})) (1 - s)
  else
    epsilonComplex (tensorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h)) {(k w (InfinitePlace.not_isReal_iff_isComplex.1 h), 0)}) *
      invLFactorComplex (tensorComplex (φ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h))
        {(k w (InfinitePlace.not_isReal_iff_isComplex.1 h), 0)}) s *
      invLFactorComplex (dualComplex (tensorComplex (ψ.co w (InfinitePlace.not_isReal_iff_isComplex.1 h))
        {(k w (InfinitePlace.not_isReal_iff_isComplex.1 h), 0)})) (1 - s)

lemma entire_infiniteComparisonFactor (φ ψ : Fam F) (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ)
    (w : InfinitePlace F) : Ent (InfiniteComparisonFactor φ ψ e k w) := by
  by_cases h : w.IsReal
  · have := ent_mul (ent_mul (ent_const (realEpsilon_ne_zero (tensorReal (φ.re w h) {(.inl (e w h, 0), 0)})))
      (invLFactorReal_ent (tensorReal (φ.re w h) {(.inl (e w h, 0), 0)})))
      (ent_refl (invLFactorReal_ent (dualReal (tensorReal (ψ.re w h) {(.inl (e w h, 0), 0)}))))
    convert this using 1; funext s; simp [InfiniteComparisonFactor, h]
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 h
    have := ent_mul (ent_mul (ent_const (complexEpsilon_ne_zero (tensorComplex (φ.co w hc) {(k w hc, 0)})))
      (invLFactorComplex_ent (tensorComplex (φ.co w hc) {(k w hc, 0)})))
      (ent_refl (invLFactorComplex_ent (dualComplex (tensorComplex (ψ.co w hc) {(k w hc, 0)}))))
    convert this using 1; funext s; simp [InfiniteComparisonFactor, h]

lemma inf_part (φ ψ c φ₁ ψ₁ ψ₂ : Fam F) (hT : IsTensorFamily₃ φ c φ₁) (hT' : IsTensorFamily₃ ψ c ψ₁) (hD : Dual ψ₁ ψ₂)
    (e : ∀ w : InfinitePlace F, w.IsReal → Bool) (k : ∀ w : InfinitePlace F, w.IsComplex → ℤ)
    (t : InfinitePlace F → ℝ) (hre : ∀ w hw, c.re w hw = {(.inl (e w hw, t w), 0)})
    (hco : ∀ w hw, c.co w hw = {(k w hw, (t w : ℂ) * I)}) (s : ℂ) :
    epsilonInfinite φ₁ * invLFactorInfinite φ₁ s * invLFactorInfinite ψ₂ (1 - s) = ∏ w, InfiniteComparisonFactor φ ψ e k w (s + t w * I) := by
  obtain ⟨-, -, hDre, hDco⟩ := hD
  simp only [epsilonInfinite, invLFactorInfinite, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  by_cases h : w.IsReal
  · simp only [h, dif_pos, InfiniteComparisonFactor]
    rw [hDre w h, hT.2.1 w h, hT'.2.1 w h, hre w h, realEpsilon_tensor_shift, invLFactorReal_shift, invLFactorReal_dual_shift]
    ring_nf
  · have hc := InfinitePlace.not_isReal_iff_isComplex.1 h
    simp only [h, dif_neg, not_false_eq_true, InfiniteComparisonFactor]
    rw [hDco w hc, hT.2.2 w hc, hT'.2.2 w hc, hco w hc, complexEpsilon_tensor_shift, invLFactorComplex_shift, invLFactorComplex_dual_shift]
    ring_nf

end ArtinGaloisProofs.LocalFactorComparisonTwist
