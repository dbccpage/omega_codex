import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section
namespace AbelianUniformBounds.P.Red
open Matrix
open SiegelZilberPink (ComparableToWeights)

variable {Γ ι : Type} [Group Γ] [Fintype ι] [DecidableEq ι]

theorem intCastMatrix_identity_eq_one (R : Type) [Ring R] : zc R (1 : Matrix ι ι ℤ) = 1 := by
  ext i j; by_cases h : i = j <;> simp [one_apply, h]

theorem intCastMatrix_transpose_square (R : Type) [Ring R] (a : Matrix ι ι ℤ) : zc R aᵀ = (zc R a)ᵀ := by
  ext; simp

theorem cancel (R : Type) [Ring R] (γ : GL ι ℤ) : zc R γ.1 * zc R γ⁻¹.1 = 1 := by
  rw [← intCastMatrix_mul₃, Units.mul_inv, intCastMatrix_identity_eq_one]

theorem cancel' (R : Type) [Ring R] (γ : GL ι ℤ) : zc R γ⁻¹.1 * zc R γ.1 = 1 := by
  rw [← intCastMatrix_mul₃, Units.inv_mul, intCastMatrix_identity_eq_one]

theorem cancelL (R : Type) [Ring R] (γ : GL ι ℤ) (X : Matrix ι ι R) : zc R γ.1 * (zc R γ⁻¹.1 * X) = X := by
  rw [← Matrix.mul_assoc, cancel, Matrix.one_mul]

theorem cancelT (R : Type) [CommRing R] (γ : GL ι ℤ) (X : Matrix ι ι R) :
    (zc R γ⁻¹.1)ᵀ * ((zc R γ.1)ᵀ * X) = X := by
  rw [← Matrix.mul_assoc, ← transpose_mul, cancel, transpose_one, Matrix.one_mul]

theorem inj (γ : GL ι ℤ) : Function.Injective (zc ℝ γ.1).mulVec := fun x y h => by
  have := congrArg (zc ℝ γ⁻¹.1).mulVec h
  simpa only [mulVec_mulVec, cancel', one_mulVec] using this

def conjHom (L : Sys Γ ι) (γ : GL ι ℤ) : Γ →* Matrix ι ι ProfiniteIntegerRing where
  toFun s := zc ProfiniteIntegerRing γ⁻¹.1 * L.ρ s * zc ProfiniteIntegerRing γ.1
  map_one' := by simp only [map_one, Matrix.mul_one]; exact cancel' ProfiniteIntegerRing γ
  map_mul' s t := by
    simp only [map_mul, Matrix.mul_assoc, cancelL]

end AbelianUniformBounds.P.Red

open Matrix AbelianUniformBounds.P.Red in
theorem AbelianUniformBounds.P.red (her : AbelianUniformBounds.HermiteReduction) : AbelianUniformBounds.PolarizedLatticeReduction := by
  intro Γ ι _ _ _ L χ polarization_condition
  obtain ⟨E, hj, ⟨hEt, hpd⟩, hinv⟩ := polarization_condition
  obtain ⟨γ, w, hw⟩ := her ι (L.jᵀ * E.map (Int.cast : ℤ → ℝ)) hpd
  have heq : (AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1)ᵀ * AbelianUniformBounds.zc ℝ (γ.1ᵀ * E * γ.1) =
      (AbelianUniformBounds.zc ℝ γ.1)ᵀ * (L.jᵀ * AbelianUniformBounds.zc ℝ E) * AbelianUniformBounds.zc ℝ γ.1 := by
    rw [AbelianUniformBounds.intCastMatrix_mul₃, AbelianUniformBounds.intCastMatrix_mul₃, intCastMatrix_transpose_square]
    simp only [transpose_mul, Matrix.mul_assoc, cancelT]
  refine ⟨γ, ⟨AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1, conjHom L γ⟩, γ.1ᵀ * E * γ.1, w, ⟨?_, fun s _ => ?_⟩,
    ⟨?_, fun s _ => ?_⟩, ⟨?_, ⟨?_, ?_⟩, fun s => ?_⟩, ?_⟩
  · show AbelianUniformBounds.zc ℝ γ.1 * (AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1) = L.j * AbelianUniformBounds.zc ℝ γ.1
    simp only [Matrix.mul_assoc, cancelL]
  · show AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1 * (AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ⁻¹.1 * L.ρ s * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1) = L.ρ s * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1
    simp only [Matrix.mul_assoc, cancelL]
  · show AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j = AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1 * AbelianUniformBounds.zc ℝ γ⁻¹.1
    simp only [Matrix.mul_assoc, cancel, Matrix.mul_one]
  · show AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ⁻¹.1 * L.ρ s = AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ⁻¹.1 * L.ρ s * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1 * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ⁻¹.1
    simp only [Matrix.mul_assoc, cancel, Matrix.mul_one]
  · show AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1 * (AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1) = -1
    simp only [Matrix.mul_assoc, cancelL]
    rw [← Matrix.mul_assoc L.j L.j, hj, Matrix.neg_mul, Matrix.one_mul, Matrix.mul_neg, cancel']
  · simp only [transpose_mul, transpose_transpose, hEt, Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
  · show ((AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1)ᵀ * AbelianUniformBounds.zc ℝ (γ.1ᵀ * E * γ.1)).PosDef
    rw [heq]
    have h := hpd.conjTranspose_mul_mul_same (inj γ)
    rwa [conjTranspose_eq_transpose_of_trivial] at h
  · show (AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ⁻¹.1 * L.ρ s * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1)ᵀ * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing (γ.1ᵀ * E * γ.1) *
        (AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ⁻¹.1 * L.ρ s * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1) = χ s • AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing (γ.1ᵀ * E * γ.1)
    rw [AbelianUniformBounds.intCastMatrix_mul₃, AbelianUniformBounds.intCastMatrix_mul₃, intCastMatrix_transpose_square]
    simp only [transpose_mul, Matrix.mul_assoc, cancelT, cancelL]
    rw [show (L.ρ s)ᵀ * (AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing E * (L.ρ s * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1)) =
      ((L.ρ s)ᵀ * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing E * L.ρ s) * AbelianUniformBounds.zc AbelianUniformBounds.ProfiniteIntegerRing γ.1 by simp only [Matrix.mul_assoc], hinv s]
    simp only [smul_mul_assoc, mul_smul_comm]
  · show SiegelZilberPink.ComparableToWeights _ ((AbelianUniformBounds.zc ℝ γ⁻¹.1 * L.j * AbelianUniformBounds.zc ℝ γ.1)ᵀ * AbelianUniformBounds.zc ℝ (γ.1ᵀ * E * γ.1)) w
    rw [heq]
    exact hw
