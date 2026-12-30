import Gln.AnabelianGeometry.ProPReciprocityLaw.Family.Varieties.Homomorphisms
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.Defs
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesComplexStructure

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.ProP.Motives.CurveMembers
open Matrix Family Subvarieties
open Varieties (rosati)

variable {g : ℕ} {Ω : Matrix (Fin g) (Fin g) ℂ} {φ : Matrix (Fin (g + g)) (Fin (g + g)) ℤ}

theorem riemannForm_mul_transpose (R : Type) [CommRing R] : riemannForm R g * (riemannForm R g)ᵀ = 1 := by
  simp [riemannForm_transpose, riemannForm_mul_self]

theorem map_riemannForm {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') :
    (riemannForm R g).map f = riemannForm R' g := by
  simp [← riemannForm_map R, ← riemannForm_map R', Function.comp_def]

theorem rosati_map (R : Type) [CommRing R] :
    (rosati φ).map Int.cast = (riemannForm R g)ᵀ * (φ.map (Int.cast : ℤ → R))ᵀ * riemannForm R g := by
  rw [rosati, ← neg_mul, ← neg_mul, ← riemannForm_transpose]
  simp only [intCast_mul, transpose_map, riemannForm_map]

theorem eq_mulVec_of_similitude {R : Type} [Field R] {M : Matrix (Fin (g + g)) (Fin (g + g)) R} {c : R}
    (hc : c ≠ 0) (hM : Mᵀ * riemannForm R g * M = c • riemannForm R g) {x y : Fin (g + g) → R}
    (h : ((riemannForm R g)ᵀ * Mᵀ * riemannForm R g) *ᵥ y = c • x) : y = M *ᵥ x := by
  have : M * c⁻¹ • ((riemannForm R g)ᵀ * Mᵀ * riemannForm R g) = 1 := mul_eq_one_comm.1 <| by
    rw [smul_mul_assoc, mul_assoc _ Mᵀ, mul_assoc, hM, mul_smul_comm, inv_smul_smul₀ hc, mul_eq_one_comm,
      riemannForm_mul_transpose]
  rw [← (inv_smul_eq_iff₀ hc).2 h, ← smul_mulVec, mulVec_mulVec, this, one_mulVec]

theorem det_periods_ne_zero (hΩ : IsPeriodMatrix Ω) :
    (periods Ω * (riemannForm ℂ g)ᵀ * (periods Ω)ᴴ).det ≠ 0 := by
  have : periods Ω * (riemannForm ℂ g)ᵀ * (periods Ω)ᴴ =
      (-2 * Complex.I) • Complex.ofRealHom.mapMatrix (Ω.map Complex.im) := by
    simp only [periods_eq, riemannForm, reindex_apply, transpose_submatrix, conjTranspose_submatrix,
      submatrix_mul_equiv, fromBlocks_transpose, fromCols_mul_fromBlocks,
      conjTranspose_fromCols_eq_fromRows_conjTranspose, fromCols_mul_fromRows]
    ext i j
    simp [hΩ.1.apply i j, Complex.ext_iff, two_mul, add_mul]
  rw [this, det_smul, ← RingHom.map_det]
  simp [hΩ.2.det_pos.ne']

theorem isLieEigenvalue_rosati (hΩ : IsPeriodMatrix Ω) (hφ : IsHom Ω Ω φ) {z : ℂ}
    (hz : IsLieEigenvalue Ω φ (star z)) : IsLieEigenvalue Ω (rosati φ) z := by
  obtain ⟨⟨A, hA⟩, x, hx, h₀⟩ := hφ, hz
  have : (A - star z • 1).det = 0 := exists_mulVec_eq_zero_iff.1 ⟨_, h₀, by
    rw [sub_mulVec, mulVec_mulVec, ← hA, ← mulVec_mulVec, hx, mulVec_smul, smul_mulVec, one_mulVec, sub_self]⟩
  obtain ⟨u, hu₀, hu⟩ := exists_mulVec_eq_zero_iff.2 ((det_conjTranspose _).trans (star_eq_zero.2 this))
  replace hu : Aᴴ *ᵥ u = z • u := by simpa [sub_mulVec, smul_mulVec, sub_eq_zero] using hu
  have hreal : (φ.map (Int.cast : ℤ → ℂ))ᵀ = (φ.map Int.cast)ᴴ := by ext; simp
  refine ⟨(riemannForm ℂ g)ᵀ *ᵥ (periods Ω)ᴴ *ᵥ u, ?_, fun h => hu₀ ?_⟩
  · rw [rosati_map, mulVec_mulVec, mul_assoc, riemannForm_mul_transpose, mul_one, mulVec_mulVec,
      Matrix.mul_assoc, hreal, ← conjTranspose_mul, hA, conjTranspose_mul]
    simp only [← mulVec_mulVec, hu, mulVec_smul]
  · exact eq_zero_of_mulVec_eq_zero (det_periods_ne_zero hΩ) (by simpa only [← mulVec_mulVec] using h)

end MainClauses.AnabelianReciprocity.ProP.Motives.CurveMembers
