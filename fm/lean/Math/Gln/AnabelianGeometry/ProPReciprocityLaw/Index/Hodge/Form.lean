import Gln.AnabelianGeometry.ProPReciprocityLaw.Index.Analytic
import Gln.AnabelianGeometry.ProPReciprocityLaw.Motives.SubvarietiesComplexStructure

set_option autoImplicit false

noncomputable section
namespace MainClauses.AnabelianReciprocity.ProP.Index
open Matrix Complex Family ProP.Count Motives.Subvarieties

namespace Hodge
variable {g : ℕ} {Ω : Mat g ℂ}

theorem hodgeForm_eq (h : IsPeriodMatrix Ω) :
    hodgeForm Ω = -riemannForm ℝ g * complexStructure Ω := by
  have split (P : Matrix (Fin g) (Fin (g + g)) ℂ) (Z : Mat g ℝ) : (Pᴴ * Z.map ofReal * P).map re =
      (P.map re)ᵀ * Z * P.map re + (P.map im)ᵀ * Z * P.map im := by
    ext i j
    simp [mul_apply, Finset.sum_add_distrib]
  have block (f : ℂ → ℝ) (Z : Mat g ℝ) : ((periods Ω).map f)ᵀ * Z * (periods Ω).map f =
      reindex finSumFinEquiv finSumFinEquiv
        (((fromCols Ω 1).map f)ᵀ * Z * (fromCols Ω (1 : Mat g ℂ)).map f) := by
    rw [periods_eq]
    rfl
  have im_one : (1 : Mat g ℂ).map im = 0 := by ext i j; simp [one_apply, apply_ite]
  rw [hodgeForm, split, block, block, complexStructure, neg_riemannForm_mul]
  simp only [← coe_reindexLinearEquiv ℝ ℝ, ← map_add, EmbeddingLike.apply_eq_iff_eq]
  simp only [fromCols_map, transpose_fromCols, fromRows_mul _ _ (Ω.map im)⁻¹, fromRows_mul_fromCols]
  simp [im_one, fromBlocks_add, (h.1.map re).eq, (h.1.map im).eq,
    mul_nonsing_inv _ h.2.det_pos.ne'.isUnit]

theorem posDef_hodgeForm (h : IsPeriodMatrix Ω) : (hodgeForm Ω).PosDef :=
  hodgeForm_eq h ▸ posDef_riemannForm_mul h

theorem hodgeForm_mul_complexStructure (h : IsPeriodMatrix Ω) :
    hodgeForm Ω * complexStructure Ω = riemannForm ℝ g := by
  simp [hodgeForm_eq h, mul_assoc, complexStructure_mul_self h]

theorem riemannForm_mul_hodgeForm (h : IsPeriodMatrix Ω) :
    riemannForm ℝ g * hodgeForm Ω = complexStructure Ω := by
  simp [hodgeForm_eq h, ← mul_assoc, riemannForm_mul_self]

theorem inv_hodgeForm (h : IsPeriodMatrix Ω) :
    (hodgeForm Ω)⁻¹ = -(complexStructure Ω * riemannForm ℝ g) :=
  inv_eq_right_inv (by simp [← mul_assoc, hodgeForm_mul_complexStructure h, riemannForm_mul_self])

end Hodge

open Hodge in
theorem hodgeFormLaws : HodgeFormLaws := by
  refine fun g Ω h => ⟨posDef_hodgeForm h, ?_, fun Ω' h' => ⟨fun e => ?_, fun γ symp hom => ?_⟩⟩
  · rw [mul_assoc, riemannForm_mul_hodgeForm h, hodgeForm_mul_complexStructure h]
  · refine complexStructure_injOn h h' ?_
    rw [← riemannForm_mul_hodgeForm h, e, riemannForm_mul_hodgeForm h']
  · have := congr(($symp).map (Int.cast : ℤ → ℝ))
    simp only [intCast_mul, riemannForm_map, transpose_map] at this
    rw [hodgeForm_eq h, hodgeForm_eq h', mul_assoc, mul_assoc, ← (isHom_iff h h').1 hom]
    simp [← mul_assoc, this]

end MainClauses.AnabelianReciprocity.ProP.Index
