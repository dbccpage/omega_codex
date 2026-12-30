import Mathlib
import Gln.AnabelianGeometry.Foundations.Assembly.FrobeniusModels.ModelExistence

noncomputable section

namespace PadicSections
namespace G
namespace PrimitiveElementIntegralModel

open Polynomial KummerReductionSourceData IntermediateField WittFunctionFieldModel

variable {k K : Type} [Field k] [Field K] [Algebra k K]

abbrev gy (y : K) : k[X] →+* k⟮y⟯ := (aeval (AdjoinSimple.gen k y)).toRingHom

theorem algebraMap_comp_adjoinGeneratorMap (y : K) : (algebraMap k⟮y⟯ K).comp (gy (k := k) y) = (aeval y).toRingHom := by
  apply Polynomial.ringHom_ext
  · intro a; simp [gy]
  · simp [gy]

theorem Ey_ne_zero_of_transcendental {y : K} (Fs : Finset k) (hT : Transcendental k y) : LinearFactorProduct₃ y Fs ≠ 0 := by
  unfold LinearFactorProduct₃
  refine mul_ne_zero (fun h => hT (h ▸ isAlgebraic_zero)) ?_
  rw [Finset.prod_ne_zero_iff]
  intro a _ h
  exact hT ((sub_eq_zero.mp h) ▸ isAlgebraic_algebraMap a)

variable {y : K} {Fs : Finset k} {th : K} {Fb : Polynomial (Polynomial k)}

theorem aeval_f (h : MDb k y Fs th Fb) : aeval th (Fb.map (gy (k := k) y)) = 0 := by
  rw [aeval_def, eval₂_map, algebraMap_comp_adjoinGeneratorMap, ← eval_map]; exact h.2.2.2.2.2.1

theorem top_eq (h : MDb k y Fs th Fb) : k⟮y⟯⟮th⟯ = ⊤ := by
  apply restrictScalars_injective k
  rw [adjoin_simple_adjoin_simple, restrictScalars_top]
  exact h.2.2.1

theorem int_th (h : MDb k y Fs th Fb) : IsIntegral k⟮y⟯ th :=
  ⟨Fb.map (gy y), h.2.2.2.1.map _, by rw [← aeval_def]; exact aeval_f h⟩

theorem minpoly_eq (h : MDb k y Fs th Fb) : minpoly k⟮y⟯ th = Fb.map (gy (k := k) y) := by
  have hi := int_th h
  have hd : (Fb.map (gy (k := k) y)).natDegree = (minpoly k⟮y⟯ th).natDegree := by
    rw [h.2.2.2.1.natDegree_map, h.2.2.2.2.1, ← adjoin.finrank hi, top_eq h, finrank_top']
  exact (eq_of_monic_of_dvd_of_natDegree_le (minpoly.monic hi) (h.2.2.2.1.map _)
    (minpoly.dvd _ _ (aeval_f h)) (le_of_eq hd)).symm

theorem aeval_deriv (h : MDb k y Fs th Fb) :
    aeval th (minpoly k⟮y⟯ th).derivative =
      (Fb.derivative.map (aeval y).toRingHom).eval th := by
  rw [minpoly_eq h, derivative_map, aeval_def, eval₂_map, algebraMap_comp_adjoinGeneratorMap, ← eval_map]

theorem sep_th (h : MDb k y Fs th Fb) : IsSeparable k⟮y⟯ th := by
  obtain ⟨u, -, hu⟩ := h.2.2.2.2.2.2
  refine (separable_iff_derivative_ne_zero (minpoly.irreducible (int_th h))).mpr ?_
  intro h0
  have := aeval_deriv h
  rw [h0, map_zero] at this
  rw [← this, mul_zero] at hu
  exact zero_ne_one hu

theorem sep (h : MDb k y Fs th Fb) : Algebra.IsSeparable k⟮y⟯ K := by
  have := (isSeparable_adjoin_simple_iff_isSeparable _ _).mpr (sep_th h)
  exact Algebra.IsSeparable.of_algHom _ _
    (IntermediateField.topEquiv.symm.trans (IntermediateField.equivOfEq (top_eq h).symm)).toAlgHom

theorem adjoin_top (h : MDb k y Fs th Fb) : Algebra.adjoin k⟮y⟯ {th} = ⊤ := by
  rw [← adjoin_simple_toSubalgebra_of_isAlgebraic (int_th h).isAlgebraic, top_eq h,
    top_toSubalgebra]

end PrimitiveElementIntegralModel
end G
end PadicSections
