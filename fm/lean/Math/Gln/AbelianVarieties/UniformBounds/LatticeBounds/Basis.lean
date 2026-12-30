import Gln.AbelianVarieties.UniformBounds.LatticeMarkingStatements

set_option autoImplicit false
noncomputable section

namespace AbelianUniformBounds.P.LatticeBasisChange₂
open Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma intCastMatrix_mul₄ {R : Type} [Ring R] (a b : Matrix ι ι ℤ) : zc R (a * b) = zc R a * zc R b := by
  ext i k; simp [zc, mul_apply]

lemma intCastMatrix_one₂ {R : Type} [Ring R] : zc R (1 : Matrix ι ι ℤ) = 1 := by
  ext i k; by_cases h : i = k <;> simp [zc, one_apply, h]

lemma cast_vec (a : Matrix ι ι ℤ) (x : ι → ℝ) :
    (zc ℂ a *ᵥ fun i => (x i : ℂ)) = fun i => ((zc ℝ a *ᵥ x) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, zc]

lemma intCastMatrix_mulVec_intCast (a : Matrix ι ι ℤ) (m : ι → ℤ) :
    (zc ℂ a *ᵥ fun i => (m i : ℂ)) = fun i => ((a *ᵥ m) i : ℂ) := by
  ext i; simp [mulVec, dotProduct, zc]

lemma cast_mul (a : Matrix ι ι ℤ) (b : Matrix ι ι ℝ) :
    (zc ℝ a * b).map Complex.ofReal = zc ℂ a * b.map Complex.ofReal := by
  ext i k; simp [zc, mul_apply]

lemma cast_mul' (b : Matrix ι ι ℝ) (a : Matrix ι ι ℤ) :
    (b * zc ℝ a).map Complex.ofReal = b.map Complex.ofReal * zc ℂ a := by
  ext i k; simp [zc, mul_apply]

lemma bij (γ : GL ι ℤ) : Function.Bijective fun x : ι → ℝ => zc ℝ γ.1 *ᵥ x := by
  refine Function.bijective_iff_has_inverse.2 ⟨fun x => zc ℝ (γ⁻¹).1 *ᵥ x, fun x => ?_, fun x => ?_⟩
  · simp only [mulVec_mulVec, ← intCastMatrix_mul₄, Units.inv_mul, intCastMatrix_one₂, one_mulVec]
  · simp only [mulVec_mulVec, ← intCastMatrix_mul₄, Units.mul_inv, intCastMatrix_one₂, one_mulVec]

end AbelianUniformBounds.P.LatticeBasisChange₂

open AbelianUniformBounds.P.LatticeBasisChange₂ Matrix in
theorem AbelianUniformBounds.P.bas : AbelianUniformBounds.PeriodBasisChange₂ := by
  intro ι _ _ g Λ P j j₁ γ hB hc
  unfold AbelianUniformBounds.IsBasis at hB ⊢
  obtain ⟨hb, hl, hj⟩ := hB
  refine ⟨?_, fun z => ?_, ?_⟩
  · have e : (fun x : ι → ℝ => (P * AbelianUniformBounds.zc ℂ γ.1) *ᵥ fun i => (x i : ℂ)) =
        (fun x : ι → ℝ => P *ᵥ fun i => (x i : ℂ)) ∘ (fun x => AbelianUniformBounds.zc ℝ γ.1 *ᵥ x) := by
      funext x; simp only [Function.comp, ← mulVec_mulVec, cast_vec]
    rw [e]; exact hb.comp (bij γ)
  · rw [hl z]; constructor
    · rintro ⟨m, rfl⟩
      refine ⟨(γ⁻¹).1 *ᵥ m, ?_⟩
      rw [← mulVec_mulVec, intCastMatrix_mulVec_intCast, mulVec_mulVec, Units.mul_inv, one_mulVec]
    · rintro ⟨m, rfl⟩
      exact ⟨γ.1 *ᵥ m, by rw [← mulVec_mulVec, intCastMatrix_mulVec_intCast]⟩
  · rw [Matrix.mul_assoc, ← cast_mul, hc, cast_mul', ← Matrix.mul_assoc, hj, Matrix.smul_mul]
