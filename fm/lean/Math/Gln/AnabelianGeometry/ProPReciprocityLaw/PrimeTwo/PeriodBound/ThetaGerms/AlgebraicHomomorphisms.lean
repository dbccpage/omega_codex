import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.DeRhamFrames
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.PeriodBound.ThetaGerms.Growth
import Gln.AnabelianGeometry.ProPReciprocityLaw.PrimeTwo.TranscendenceDegreeCount.Products.Basic

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc

open Matrix ProP.Family ProP.Family.Varieties Germs

theorem homsAreAlgebraic : HomsAreAlgebraic := by
  intro g g' Ω Ω' S F F' φ _ hV hV' h h' hφ
  have inv : (prodMatrix F F')⁻¹ = prodMatrix F⁻¹ F'⁻¹ := inv_eq_left_inv <| by
    rw [prodMatrix_mul, nonsing_inv_mul _ (isUnit_det_frame h), nonsing_inv_mul _ (isUnit_det_frame h'),
      prodMatrix_one]
  have int {p q : Type} (A : Matrix p q ℤ) (i j) : A.map Int.cast i j ∈ ProP.Count.algebraicOver S :=
    isAlgebraic_intCast _
  have cast {p q r : Type} [Fintype q] (A : Matrix p q ℤ) (B : Matrix q r ℤ) :
      A.map (Int.cast : ℤ → ℂ) * B.map (Int.cast : ℤ → ℂ) = (A * B).map Int.cast :=
    (Matrix.map_mul (f := Int.castRingHom ℂ)).symm
  have mem := mul_mem_algebraicOver (int (product Ω Ω').snd) (mul_mem_algebraicOver
    (endomorphism_mem (Two.Count.Products.isDeRhamFrame_prod hV.1 hV'.1 h h')
      ((isVarietyOver_prod_iff hV.1 hV'.1).2 ⟨hV, hV'⟩)
      (isHom_mul (product Ω Ω').isHom_inr (isHom_mul hφ (product Ω Ω').isHom_fst))) (int (product Ω Ω').inl))
  rw [inv, Matrix.mul_assoc, prodMatrix_mul_inl] at mem
  simp only [← Matrix.mul_assoc, snd_mul_prodMatrix] at mem
  rw [Matrix.mul_assoc F', cast, Matrix.mul_assoc F', cast] at mem
  simp only [← Matrix.mul_assoc, (product Ω Ω').snd_mul_inr, Matrix.one_mul] at mem
  rwa [Matrix.mul_assoc φ, (product Ω Ω').fst_mul_inl, Matrix.mul_one] at mem

end MainClauses.AnabelianReciprocity.ProP.Two.SmallDisc
