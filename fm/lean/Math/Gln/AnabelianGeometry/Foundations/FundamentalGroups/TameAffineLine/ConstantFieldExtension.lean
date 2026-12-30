import Mathlib
import Gln.AnabelianGeometry.Foundations.FundamentalGroups.TameAffineLine.Constants

noncomputable section
namespace PadicSections
namespace G

open Polynomial

variable {F : Type} [Field F]

theorem nonZeroDivisors_constantsAlgClosure_le_comap_aeval [Finite F] :
    nonZeroDivisors (ConstantsAlgClosure F)[X] ≤ (nonZeroDivisors (HE.Cl (RatFunc F))).comap
      (aeval (R := ConstantsAlgClosure F) (HE.ratFuncVariableInClosure (F := F))).toRingHom := by
  intro f hf
  refine mem_nonZeroDivisors_of_ne_zero ?_
  exact fun h => transcendental_zz_over_constantsAlgClosure (F := F) ⟨f, nonZeroDivisors.ne_zero hf, h⟩

def ConstantRatFuncEmbedding [Finite F] : RatFunc (ConstantsAlgClosure F) →+* HE.Cl (RatFunc F) :=
  RatFunc.liftRingHom (aeval (R := ConstantsAlgClosure F) (HE.ratFuncVariableInClosure (F := F))).toRingHom nonZeroDivisors_constantsAlgClosure_le_comap_aeval

theorem HhpFhbC2_ι_pol [Finite F] (f : (ConstantsAlgClosure F)[X]) :
    ConstantRatFuncEmbedding (algebraMap _ (RatFunc (ConstantsAlgClosure F)) f) = aeval (HE.ratFuncVariableInClosure (F := F)) f :=
  RatFunc.liftRingHom_algebraMap _ _ f

theorem constantRatFuncEmbedding_X [Finite F] : ConstantRatFuncEmbedding (RatFunc.X : RatFunc (ConstantsAlgClosure F)) = HE.ratFuncVariableInClosure := by
  rw [← RatFunc.algebraMap_X, HhpFhbC2_ι_pol, aeval_X]

theorem constantRatFuncEmbedding_C [Finite F] (c : ConstantsAlgClosure F) :
    ConstantRatFuncEmbedding (algebraMap _ (RatFunc (ConstantsAlgClosure F)) c) = (c : HE.Cl (RatFunc F)) := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, HhpFhbC2_ι_pol, aeval_C]
  rfl

theorem constantRatFunc_fix [Finite F] (p : ℕ) [CharP F p] (g : HE.GK (RatFunc F))
    (hg : ∀ x ∈ HE.kSet (K := RatFunc F) p, g x = x) (y : RatFunc (ConstantsAlgClosure F)) :
    g (ConstantRatFuncEmbedding y) = ConstantRatFuncEmbedding y := by
  have h : (g.toRingHom.comp ConstantRatFuncEmbedding) = ConstantRatFuncEmbedding := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (ConstantsAlgClosure F)[X])
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply]
      rw [HhpFhbC2_ι_pol, aeval_C]
      exact hg _ (coe_constantsAlgClosure_mem_kSet p c)
    · simp only [RingHom.comp_apply]
      rw [HhpFhbC2_ι_pol, aeval_X]
      exact g.commutes RatFunc.X
  exact RingHom.congr_fun h y

theorem nonZeroDivisors_le_comap_constantExt :
    nonZeroDivisors F[X] ≤ (nonZeroDivisors (RatFunc (ConstantsAlgClosure F))).comap ((algebraMap (ConstantsAlgClosure F)[X] (RatFunc (ConstantsAlgClosure F))).comp
      (Polynomial.mapRingHom (algebraMap F (ConstantsAlgClosure F)))) := by
  intro f hf
  refine mem_nonZeroDivisors_of_ne_zero ?_
  rw [RingHom.comp_apply, Polynomial.coe_mapRingHom]
  refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
  exact (Polynomial.map_ne_zero_iff (algebraMap F _).injective).2 (nonZeroDivisors.ne_zero hf)

def RatFuncConstantExtension : RatFunc F →+* RatFunc (ConstantsAlgClosure F) :=
  RatFunc.liftRingHom _ nonZeroDivisors_le_comap_constantExt

theorem embedding_ratFuncConstantExtension_eq_algebraMap [Finite F] (x : RatFunc F) :
    ConstantRatFuncEmbedding (RatFuncConstantExtension x) = algebraMap (RatFunc F) (HE.Cl (RatFunc F)) x := by
  have h : ConstantRatFuncEmbedding.comp RatFuncConstantExtension = algebraMap (RatFunc F) (HE.Cl (RatFunc F)) := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors F[X])
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, RatFuncConstantExtension, RatFunc.liftRingHom_algebraMap,
        Polynomial.coe_mapRingHom, Polynomial.map_C, HhpFhbC2_ι_pol, aeval_C]
      rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
      rfl
    · simp only [RingHom.comp_apply, RatFuncConstantExtension, RatFunc.liftRingHom_algebraMap,
        Polynomial.coe_mapRingHom, Polynomial.map_X, HhpFhbC2_ι_pol, aeval_X]
      rw [RatFunc.algebraMap_X]
      rfl
  exact RingHom.congr_fun h x

end G
end PadicSections
