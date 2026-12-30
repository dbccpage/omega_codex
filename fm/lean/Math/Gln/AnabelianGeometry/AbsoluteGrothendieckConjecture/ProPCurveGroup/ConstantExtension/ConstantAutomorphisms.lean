import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ProPCurveGroup.ConstantExtension.RuptureField

namespace AbsoluteGrothendieck.CurveSurfaceGroup
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.TowerFormsPoints.FunctionFieldLemmas Polynomial
noncomputable section

section
variable {k k' : Type} [Field k] [Field k'] [Algebra k k']

def ratFuncConstantMap (σ : k' ≃ₐ[k] k') : RatFunc k' →+* RatFunc k' :=
  RatFunc.mapRingHom (Polynomial.mapRingHom (σ : k' →+* k'))
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ σ.injective))

theorem sR_alg (σ : k' ≃ₐ[k] k') (q : k'[X]) :
    ratFuncConstantMap σ (algebraMap k'[X] (RatFunc k') q) = algebraMap k'[X] (RatFunc k') (q.map (σ : k' →+* k')) := by
  have h : algebraMap k'[X] (RatFunc k') q =
      algebraMap k'[X] (RatFunc k') q / algebraMap k'[X] (RatFunc k') 1 := by
    rw [map_one, div_one]
  rw [h, ratFuncConstantMap, RatFunc.coe_mapRingHom_eq_coe_map, RatFunc.map_apply_div]
  simp only [map_one, div_one]
  rfl

theorem sR_C (σ : k' ≃ₐ[k] k') (c : k') :
    ratFuncConstantMap σ (algebraMap k' (RatFunc k') c) = algebraMap k' (RatFunc k') (σ c) := by
  rw [RatFunc.algebraMap_eq_C, ← RatFunc.algebraMap_C, sR_alg, Polynomial.map_C,
    RatFunc.algebraMap_C]
  rfl

theorem ratFuncConstantMap_X (σ : k' ≃ₐ[k] k') : ratFuncConstantMap σ RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, sR_alg, Polynomial.map_X]

theorem sR_mul (σ τ : k' ≃ₐ[k] k') : ratFuncConstantMap (σ * τ) = (ratFuncConstantMap σ).comp (ratFuncConstantMap τ) := by
  apply ratFunc_ringHom_ext_const_X₂
  · intro c
    simp only [RingHom.comp_apply, sR_C, AlgEquiv.mul_apply]
  · simp only [RingHom.comp_apply, ratFuncConstantMap_X]

theorem ratFuncConstantMap_one : ratFuncConstantMap (1 : k' ≃ₐ[k] k') = RingHom.id _ := by
  apply ratFunc_ringHom_ext_const_X₂
  · intro c
    simp only [RingHom.id_apply, sR_C, AlgEquiv.one_apply]
  · simp only [RingHom.id_apply, ratFuncConstantMap_X]

theorem constantAutomorphism_comp_constExt [CharZero k] [CharZero k'] (σ : k' ≃ₐ[k] k') :
    (ratFuncConstantMap σ).comp (constExt k k') = constExt k k' := by
  apply ratFunc_ringHom_ext_const_X₂
  · intro c
    simp only [RingHom.comp_apply, ext_constExt_C, sR_C, AlgEquiv.commutes]
  · simp only [RingHom.comp_apply, constExtResidue_constExt_X, ratFuncConstantMap_X]

theorem adjoinRootCoeffLift_congr {R : Type} [CommRing R] (P : R[X]) {s t : R →+* R} (hs : P.map s = P)
    (ht : P.map t = P) (h : s = t) : adjoinRootCoeffLift P s hs = adjoinRootCoeffLift P t ht := by
  subst h
  rfl
end

section
variable (k k' : Type) [Field k] [Field k'] [CharZero k] [CharZero k'] [IsAlgClosed k] [Algebra k k']
  (M : Type) [Field M] [Algebra (RatFunc k) M] [FiniteDimensional (RatFunc k) M] [Algebra k M]
  [IsScalarTower k (RatFunc k) M]

theorem constExtMinpoly_map_ratFuncConstantMap (σ : k' ≃ₐ[k] k') : (constExtMinpoly k k' M).map (ratFuncConstantMap σ) = constExtMinpoly k k' M := by
  rw [constExtMinpoly, Polynomial.map_map, constantAutomorphism_comp_constExt]

def constantExtensionMap₃ (σ : k' ≃ₐ[k] k') : AdjoinRoot (constExtMinpoly k k' M) →+* AdjoinRoot (constExtMinpoly k k' M) :=
  adjoinRootCoeffLift _ (ratFuncConstantMap σ) (constExtMinpoly_map_ratFuncConstantMap k k' M σ)

theorem constantExtensionMap_mul (σ τ : k' ≃ₐ[k] k') : constantExtensionMap₃ k k' M (σ * τ) = (constantExtensionMap₃ k k' M σ).comp (constantExtensionMap₃ k k' M τ) := by
  rw [constantExtensionMap₃, constantExtensionMap₃, constantExtensionMap₃, adjoinRootCoeffLift_comp _ _ _ _ _ (by rw [← sR_mul]; exact constExtMinpoly_map_ratFuncConstantMap k k' M _)]
  exact adjoinRootCoeffLift_congr _ _ _ (sR_mul σ τ)

theorem constantExtensionMap_one : constantExtensionMap₃ k k' M 1 = RingHom.id _ := by
  rw [constantExtensionMap₃, adjoinRootCoeffLift_congr _ _ (by rw [Polynomial.map_id]) ratFuncConstantMap_one, adjoinRootCoeffLift_id]

def constantExtensionAction : (k' ≃ₐ[k] k') →* RingAut (AdjoinRoot (constExtMinpoly k k' M)) where
  toFun σ := RingEquiv.ofRingHom (constantExtensionMap₃ k k' M σ) (constantExtensionMap₃ k k' M σ⁻¹)
    (by rw [← constantExtensionMap_mul, mul_inv_cancel, constantExtensionMap_one])
    (by rw [← constantExtensionMap_mul, inv_mul_cancel, constantExtensionMap_one])
  map_one' := by
    ext x
    simp [constantExtensionMap_one]
  map_mul' σ τ := by
    ext x
    simp [constantExtensionMap_mul]

theorem constantExtensionAction_apply (σ : k' ≃ₐ[k] k') (x : AdjoinRoot (constExtMinpoly k k' M)) :
    constantExtensionAction k k' M σ x = constantExtensionMap₃ k k' M σ x := rfl

theorem constantAction_ruptureEmbedding (σ : k' ≃ₐ[k] k') (a : M) : constantExtensionAction k k' M σ (toConstantExtension₂ k k' M a) = toConstantExtension₂ k k' M a := by
  rw [constantExtensionAction_apply]
  have h : (constantExtensionMap₃ k k' M σ).comp (toConstantExtension₂ k k' M) = toConstantExtension₂ k k' M := by
    apply powerBasis_ringHom_ext (functionFieldPowerBasis k M)
    · intro g
      rw [RingHom.comp_apply, ruptureEmbedding_algebraMap, constantExtensionMap₃, adjoinRootCoeffLift_of, ← RingHom.comp_apply (ratFuncConstantMap σ), constantAutomorphism_comp_constExt]
    · rw [RingHom.comp_apply, ruptureEmbedding_gen, constantExtensionMap₃, adjoinRootCoeffLift_root]
  exact congrArg (fun q => q a) h

theorem constantExtensionAction_algebraMap (σ : k' ≃ₐ[k] k') (c : k') :
    constantExtensionAction k k' M σ (algebraMap k' _ c) = algebraMap k' (AdjoinRoot (constExtMinpoly k k' M)) (σ c) := by
  rw [constantExtensionAction_apply, algebraMap_adjoinRoot_constExtMinpoly, algebraMap_adjoinRoot_constExtMinpoly, constantExtensionMap₃, adjoinRootCoeffLift_of, sR_C]

end
end
end AbsoluteGrothendieck.CurveSurfaceGroup
