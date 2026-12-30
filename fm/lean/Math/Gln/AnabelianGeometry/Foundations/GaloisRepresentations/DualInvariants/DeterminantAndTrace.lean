import Mathlib
import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.DualInvariants.Reduction

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open Matrix B CurveTraceFormula GeometricTowerFields

theorem dualInvariantsVanishOpen_snorm {l : ℕ} [Fact l.Prime] (u : EllAdicAlgClosure l) (hu : ‖u - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2) :
    ‖u‖ = 1 := by
  have hlt : ‖u - 1‖ < ‖(1 : EllAdicAlgClosure l)‖ := by
    rw [norm_one]
    exact lt_of_le_of_lt hu (pow_lt_one₀ (norm_nonneg _) (ellAdicAlgClosure_norm_prime_lt_one l) (by norm_num))
  have h := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne
  rw [sub_add_cancel, norm_one] at h
  rw [h, max_eq_right (by rw [norm_one] at hlt; exact hlt.le)]

theorem dualInvariantsVanishOpen_det {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ)
    (hs2 : ∀ g, (s g : EllAdicAlgClosure l) ^ 2 = j (Matrix.det (W g : Matrix (Fin 2) (Fin 2) E))) (g : HE.GK C) :
    (normalizedRepMatrix j W s g).det = 1 := by
  have h := hs2 g
  rw [Matrix.det_fin_two] at h
  simp only [map_sub, map_mul] at h
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  rw [Matrix.det_fin_two]
  simp only [normalizedRepMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul, Units.val_inv_eq_inv_val]
  field_simp
  linear_combination -h

theorem dualInvariantsVanishOpen_tr {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (g : HE.GK C) :
    j (Matrix.trace (W g : Matrix (Fin 2) (Fin 2) E)) = (s g : EllAdicAlgClosure l) * (normalizedRepMatrix j W s g).trace := by
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  simp only [Matrix.trace_fin_two, normalizedRepMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
    Units.val_inv_eq_inv_val, map_add]
  field_simp

theorem dualInvariantsVanishOpen_close {l : ℕ} [Fact l.Prime] {C E : Type} [Field C] [Field E] [Algebra ℚ_[l] E]
    [TopologicalSpace E] (j : E →ₐ[ℚ_[l]] EllAdicAlgClosure l) (W : HE.GK C →* Matrix.GeneralLinearGroup (Fin 2) E)
    (hW : IsUnramifiedOneModCube l W) (s : HE.GK C →* (EllAdicAlgClosure l)ˣ) (hs1 : ∀ g, ‖(s g : EllAdicAlgClosure l) - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2)
    (g : HE.GK C) (i k : Fin 2) :
    ‖normalizedRepMatrix j W s g i k - (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
  have hx := norm_le_pow_of_inPowMulIntegralClosure l 3 j _ (hW.2 g i k)
  have hsn : ‖(s g : EllAdicAlgClosure l)‖ = 1 := dualInvariantsVanishOpen_snorm _ (hs1 g)
  have hs0 : (s g : EllAdicAlgClosure l) ≠ 0 := (s g).ne_zero
  have hl1 : ‖(l : EllAdicAlgClosure l)‖ ≤ 1 := (ellAdicAlgClosure_norm_prime_lt_one l).le
  have hl0 : 0 ≤ ‖(l : EllAdicAlgClosure l)‖ := norm_nonneg _
  set x := j ((W g : Matrix (Fin 2) (Fin 2) E) i k - (1 : Matrix (Fin 2) (Fin 2) E) i k) with hxdef
  have hx2 : ‖x‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := hx.trans (by
    calc ‖(l : EllAdicAlgClosure l)‖ ^ 3 = ‖(l : EllAdicAlgClosure l)‖ ^ 2 * ‖(l : EllAdicAlgClosure l)‖ := by ring
      _ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 * 1 := by gcongr
      _ = _ := mul_one _)
  have hsi : ‖(s g : EllAdicAlgClosure l)⁻¹ - 1‖ ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 := by
    have : (s g : EllAdicAlgClosure l)⁻¹ - 1 = -((s g : EllAdicAlgClosure l) - 1) * (s g : EllAdicAlgClosure l)⁻¹ := by field_simp; ring
    rw [this, norm_mul, norm_neg, norm_inv, hsn, inv_one, mul_one]; exact hs1 g
  have hW' : j ((W g : Matrix (Fin 2) (Fin 2) E) i k) = x + (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k := by
    rw [hxdef, map_sub, Matrix.one_apply, Matrix.one_apply]; split_ifs <;> simp
  have heq : normalizedRepMatrix j W s g i k - (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k =
      (s g : EllAdicAlgClosure l)⁻¹ * x + ((s g : EllAdicAlgClosure l)⁻¹ - 1) * (1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k := by
    simp only [normalizedRepMatrix, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul,
      Units.val_inv_eq_inv_val]
    rw [hW']; ring
  rw [heq]
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_mul, norm_inv, hsn, inv_one, one_mul]; exact hx2
  · rw [norm_mul]
    have h1 : ‖(1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k‖ ≤ 1 := by
      rw [Matrix.one_apply]; split_ifs <;> simp
    calc ‖(s g : EllAdicAlgClosure l)⁻¹ - 1‖ * ‖(1 : Matrix (Fin 2) (Fin 2) (EllAdicAlgClosure l)) i k‖
        ≤ ‖(l : EllAdicAlgClosure l)‖ ^ 2 * 1 := mul_le_mul hsi h1 (norm_nonneg _) (by positivity)
      _ = _ := mul_one _

end FunctionFieldLFunctionRoots
end G
end PadicSections
