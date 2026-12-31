import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.AlgebraicConstants

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

def ratFuncConstantsAut₂ (σ : AA K Ω ≃ₐ[K] AA K Ω) : RatFunc (AA K Ω) ≃+* RatFunc (AA K Ω) :=
  IsFractionRing.ringEquivOfRingEquiv (Polynomial.mapEquiv σ.toRingEquiv)

theorem ratFuncConstantsAut_C (σ : AA K Ω ≃ₐ[K] AA K Ω) (a : AA K Ω) : ratFuncConstantsAut₂ σ (RatFunc.C a) = RatFunc.C (σ a) := by
  rw [← RatFunc.algebraMap_C, ratFuncConstantsAut₂, IsFractionRing.ringEquivOfRingEquiv_algebraMap, Polynomial.mapEquiv_apply,
    Polynomial.map_C, RatFunc.algebraMap_C]
  rfl

theorem ratFuncConstantsAut_psi (σ : AA K Ω ≃ₐ[K] AA K Ω) (f : RatFunc K) : ratFuncConstantsAut₂ σ (psi K Ω f) = psi K Ω f := by
  have h : (ratFuncConstantsAut₂ σ : RatFunc (AA K Ω) →+* RatFunc (AA K Ω)).comp (psi K Ω) = psi K Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
    refine RingHom.ext fun p => ?_
    simp only [RingHom.comp_apply]
    rw [psi, RatFunc.liftRingHom_algebraMap, RingHom.comp_apply, Polynomial.coe_mapRingHom, RingEquiv.coe_toRingHom,
      ratFuncConstantsAut₂, IsFractionRing.ringEquivOfRingEquiv_algebraMap, Polynomial.mapEquiv_apply, Polynomial.map_map]
    congr 2
    ext c
    exact congrArg Subtype.val (σ.commutes c)
  exact RingHom.congr_fun h f

theorem constantsRestriction_surjective : Function.Surjective (rs (K := K) (Ω := Ω)) := by
  intro σ
  let σ' : AA K Ω ≃ₐ[K] AA K Ω := (rsI.symm.trans σ).trans rsI
  let τ0 : Ω ≃+* Ω := IsAlgClosure.equivOfEquiv Ω Ω (ratFuncConstantsAut₂ σ')
  have hτ : ∀ f, τ0 (algebraMap (RatFunc (AA K Ω)) Ω f) = algebraMap (RatFunc (AA K Ω)) Ω (ratFuncConstantsAut₂ σ' f) :=
    IsAlgClosure.equivOfEquiv_algebraMap Ω Ω (ratFuncConstantsAut₂ σ')
  let τ : Ω ≃ₐ[RatFunc K] Ω := AlgEquiv.ofRingEquiv (f := τ0) (fun f => by
    rw [← ge_psi_apply, hτ, ratFuncConstantsAut_psi])
  refine ⟨τ, ?_⟩
  ext z
  apply (rsι (K := K) (Ω := Ω)).injective
  rw [constantsRestriction_spec]
  show τ0 (rsι z) = rsι (σ z)
  rw [constantsEmbedding_apply, constantsEmbedding_apply, ← ge_phi_C, hτ, ratFuncConstantsAut_C, ge_phi_C]
  congr 1
  simp [σ']

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
