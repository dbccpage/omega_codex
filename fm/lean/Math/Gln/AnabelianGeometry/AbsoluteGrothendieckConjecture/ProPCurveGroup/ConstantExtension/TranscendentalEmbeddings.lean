import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.ConstantAutomorphisms

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas Polynomial
noncomputable section

def ratFuncTranscendentalEmbedding {K L : Type} [Field K] [Field L] [Algebra K L] (w : L) (hw : Transcendental K w) :
    RatFunc K →ₐ[K] L :=
  (IntermediateField.adjoin K {w}).val.comp (RatFunc.algEquivOfTranscendental w hw).toAlgHom

theorem transcendentalEmbedding_X {K L : Type} [Field K] [Field L] [Algebra K L] (w : L) (hw : Transcendental K w) :
    ratFuncTranscendentalEmbedding w hw RatFunc.X = w := by
  simp [ratFuncTranscendentalEmbedding]

section
variable (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
  [IsScalarTower k (RatFunc k) M]

theorem exists_algHom_X_eq_of_transcendental {L : Type} [Field L] [IsAlgClosed L] [Algebra k L] (w : L) (hw : Transcendental k w) :
    ∃ φ : M →ₐ[k] L, φ (algebraMap (RatFunc k) M RatFunc.X) = w := by
  letI : Algebra (RatFunc k) L := (ratFuncTranscendentalEmbedding w hw).toRingHom.toAlgebra
  haveI : IsScalarTower k (RatFunc k) L :=
    IsScalarTower.of_algebraMap_eq (fun c => ((ratFuncTranscendentalEmbedding w hw).commutes c).symm)
  let f : M →ₐ[RatFunc k] L := IsAlgClosed.lift
  refine ⟨f.restrictScalars k, ?_⟩
  rw [AlgHom.restrictScalars_apply, f.commutes]
  exact transcendentalEmbedding_X w hw

theorem exists_algHom_extend_toConstantExtension (K : Type) [Field K] [CharZero K] [Algebra k K] {L : Type} [Field L] [Algebra k L]
    [Algebra K L] [IsScalarTower k K L] (φ : M →ₐ[k] L)
    (hφ : Transcendental K (φ (algebraMap (RatFunc k) M RatFunc.X))) :
    ∃ f : AdjoinRoot (constExtMinpoly k K M) →ₐ[K] L, ∀ a : M, f (toConstantExtension₂ k K M a) = φ a := by
  set b := ratFuncTranscendentalEmbedding _ hφ with hbdef
  have hb : (b : RatFunc K →+* L).comp (constExt k K) = (φ : M →+* L).comp (algebraMap (RatFunc k) M) := by
    apply ratFunc_ringHom_ext_const_X₂
    · intro c
      simp only [RingHom.comp_apply, ext_constExt_C, RingHom.coe_coe, AlgHom.commutes]
      rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply, AlgHom.commutes]
    · simp only [RingHom.comp_apply, constExtResidue_constExt_X, RingHom.coe_coe]
      exact transcendentalEmbedding_X _ hφ
  have hr : eval₂ (b : RatFunc K →+* L) (φ (functionFieldPowerBasis k M).gen) (constExtMinpoly k K M) = 0 := by
    rw [constExtMinpoly, eval₂_map, hb]
    have hint : IsIntegral (RatFunc k) (functionFieldPowerBasis k M).gen := IsIntegral.of_finite _ _
    have h0 := minpoly.aeval (RatFunc k) (functionFieldPowerBasis k M).gen
    rw [aeval_def] at h0
    have h1 := Polynomial.hom_eval₂ (minpoly (RatFunc k) (functionFieldPowerBasis k M).gen) (algebraMap (RatFunc k) M)
      (φ : M →+* L) (functionFieldPowerBasis k M).gen
    rw [h0, map_zero] at h1
    exact h1.symm
  let g0 : AdjoinRoot (constExtMinpoly k K M) →+* L := AdjoinRoot.lift (b : RatFunc K →+* L) _ hr
  let g : AdjoinRoot (constExtMinpoly k K M) →ₐ[K] L :=
    { g0 with
      commutes' := fun c => by
        show g0 (algebraMap K _ c) = _
        rw [algebraMap_adjoinRoot_constExtMinpoly]
        simp only [g0, AdjoinRoot.lift_of, RingHom.coe_coe, AlgHom.commutes] }
  refine ⟨g, fun a => ?_⟩
  have h : g0.comp (toConstantExtension₂ k K M) = (φ : M →+* L) := by
    apply powerBasis_ringHom_ext (functionFieldPowerBasis k M)
    · intro r
      rw [RingHom.comp_apply, ruptureEmbedding_algebraMap]
      simp only [g0, AdjoinRoot.lift_of]
      exact congrArg (fun q : RatFunc k →+* L => q r) hb
    · rw [RingHom.comp_apply, ruptureEmbedding_gen]
      simp only [g0, AdjoinRoot.lift_root, RingHom.coe_coe]
  exact congrArg (fun q : M →+* L => q a) h

end
end
end AbsoluteGrothendieck.CurveSurfaceGroup
