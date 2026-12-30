import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SpectralMeasure.DiagonalExistence
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField Filter MeasureTheory Topology
open scoped Classical ENNReal InnerProductSpace
noncomputable section
namespace ArtinGaloisProofs.HeckeSpectralMeasurePair
open ArtinGalois.Aut ArtinGalois.Pair ArtinGalois.Par ArtinGalois.AutomorphicAnalyticInputs ArtinGalois.AdelicMeasuresSpectralDensities ArtinGalois.AutomorphicHeckeAnalysis

theorem pol_pt (A A' B B' : ℂ) :
    (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) *
      ((A + Complex.I ^ (j : ℕ) * A') * star (B + Complex.I ^ (j : ℕ) * B')) = A * star B' := by
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, star_add, star_mul', star_pow,
    Complex.star_def, Complex.conj_I]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
    show Complex.I ^ 5 = Complex.I by rw [pow_succ, Complex.I_pow_four, one_mul],
    show Complex.I ^ 6 = -1 by rw [show 6 = 4 + 2 by rfl, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul],
    show Complex.I ^ 9 = Complex.I by rw [show 9 = 4 + 4 + 1 by rfl, pow_add, pow_add, Complex.I_pow_four, pow_one]; ring]
  ring

theorem pol_inner {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] (A : E →L[ℂ] E) (x y : E) :
    (1 / 4 : ℂ) * ∑ j : Fin 4, Complex.I ^ (j : ℕ) *
      ⟪y + Complex.I ^ (j : ℕ) • x, A (y + Complex.I ^ (j : ℕ) • x)⟫_ℂ = ⟪x, A y⟫_ℂ := by
  simp only [map_add, map_smul, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two, map_pow, Complex.conj_I]
  have h3 : ((3 : Fin 4) : ℕ) = 3 := rfl
  rw [h3]
  ring_nf
  simp only [Complex.I_sq, Complex.I_pow_four, show Complex.I ^ 3 = -Complex.I by rw [pow_succ, Complex.I_sq]; ring,
    show Complex.I ^ 5 = Complex.I by rw [pow_succ, Complex.I_pow_four, one_mul],
    show Complex.I ^ 6 = -1 by rw [show 6 = 4 + 2 by rfl, pow_add, Complex.I_pow_four, Complex.I_sq, one_mul],
    show Complex.I ^ 9 = Complex.I by rw [show 9 = 4 + 4 + 1 by rfl, pow_add, pow_add, Complex.I_pow_four, pow_one]; ring]
  ring

end ArtinGaloisProofs.HeckeSpectralMeasurePair
