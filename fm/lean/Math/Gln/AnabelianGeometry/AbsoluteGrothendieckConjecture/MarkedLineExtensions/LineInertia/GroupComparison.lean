import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.Basic

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable (K : Type) [Field K] (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

def psi : RatFunc K →+* RatFunc (AA K Ω) :=
  RatFunc.liftRingHom ((algebraMap (AA K Ω)[X] (RatFunc (AA K Ω))).comp (Polynomial.mapRingHom (algebraMap K (AA K Ω))))
    fun p hp ↦ by
      rw [Submonoid.mem_comap, mem_nonZeroDivisors_iff_ne_zero, RingHom.comp_apply, Polynomial.coe_mapRingHom]
      refine (map_ne_zero_iff _ (IsFractionRing.injective _ _)).2 ?_
      exact (Polynomial.map_ne_zero_iff (algebraMap K (AA K Ω)).injective).2 (nonZeroDivisors.ne_zero hp)

theorem ge_psi : (algebraMap (RatFunc (AA K Ω)) Ω).comp (psi K Ω) = algebraMap (RatFunc K) Ω := by
  apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
  apply Polynomial.ringHom_ext
  · intro a
    rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, psi, RatFunc.liftRingHom_algebraMap,
      RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_C, ge_phi_poly, ev, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_C, RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
  · rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.comp_apply, psi, RatFunc.liftRingHom_algebraMap,
      RingHom.comp_apply, Polynomial.coe_mapRingHom, Polynomial.map_X, ge_phi_poly, ev, Polynomial.coe_eval₂RingHom,
      Polynomial.eval₂_X, RatFunc.algebraMap_X]

theorem ge_psi_apply (f : RatFunc K) : algebraMap (RatFunc (AA K Ω)) Ω (psi K Ω f) = algebraMap (RatFunc K) Ω f := by
  rw [← ge_psi K Ω, RingHom.comp_apply]

instance isAlgClosureRatFuncConstants : IsAlgClosure (RatFunc (AA K Ω)) Ω := by
  refine ⟨IsAlgClosure.isAlgClosed (RatFunc K), ⟨fun z ↦ ?_⟩⟩
  obtain ⟨p, hp, hz⟩ := (IsAlgClosure.isAlgebraic (R := RatFunc K) (K := Ω)).isAlgebraic z
  refine ⟨p.map (psi K Ω), (Polynomial.map_ne_zero_iff (psi K Ω).injective).2 hp, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map, ge_psi, ← Polynomial.aeval_def, hz]

variable {K Ω}

theorem algEquiv_fixes_ratFunc_base (σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) (f : RatFunc K) :
    σ (algebraMap (RatFunc K) Ω f) = algebraMap (RatFunc K) Ω f := by
  rw [← ge_psi_apply, σ.commutes]

theorem algEquiv_fixes_algebraicConstants (σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) (c : AA K Ω) : σ (algebraMap (AA K Ω) Ω c) = algebraMap (AA K Ω) Ω c := by
  rw [IsScalarTower.algebraMap_apply (AA K Ω) (RatFunc (AA K Ω)) Ω, σ.commutes]

theorem ge_alg_mem {z : Ω} (hz : IsAlgebraic K z) : ∃ c : AA K Ω, algebraMap (AA K Ω) Ω c = z :=
  ⟨⟨z, mem_algebraicClosure_iff.2 hz⟩, rfl⟩

variable (K Ω)

def iota : (Ω ≃ₐ[RatFunc (AA K Ω)] Ω) →* (Ω ≃ₐ[RatFunc K] Ω) where
  toFun σ := AlgEquiv.ofRingEquiv (f := σ.toRingEquiv) (algEquiv_fixes_ratFunc_base σ)
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

variable {K Ω}

@[simp] theorem ge_iota_apply (σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) (z : Ω) : iota K Ω σ z = σ z := rfl

theorem ge_iota_geo (σ : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) : iota K Ω σ ∈ Geo K Ω := fun z hz ↦ by
  obtain ⟨c, rfl⟩ := ge_alg_mem hz
  exact algEquiv_fixes_algebraicConstants σ c

theorem ge_geo_phi {γ : Ω ≃ₐ[RatFunc K] Ω} (hγ : γ ∈ Geo K Ω) (f : RatFunc (AA K Ω)) :
    γ (algebraMap (RatFunc (AA K Ω)) Ω f) = algebraMap (RatFunc (AA K Ω)) Ω f := by
  have h : (γ.toRingEquiv.toRingHom).comp (algebraMap (RatFunc (AA K Ω)) Ω) = algebraMap (RatFunc (AA K Ω)) Ω := by
    apply IsLocalization.ringHom_ext (nonZeroDivisors (AA K Ω)[X])
    apply Polynomial.ringHom_ext
    · intro a
      simp only [RingHom.comp_apply, RatFunc.algebraMap_C, ge_phi_C]
      exact hγ _ (mem_algebraicClosure_iff.1 a.2)
    · simp only [RingHom.comp_apply, RatFunc.algebraMap_X, ge_phi_X]
      exact γ.commutes RatFunc.X
  exact congrArg (fun g : RatFunc (AA K Ω) →+* Ω ↦ g f) h

def kap (γ : Ω ≃ₐ[RatFunc K] Ω) (hγ : γ ∈ Geo K Ω) : Ω ≃ₐ[RatFunc (AA K Ω)] Ω :=
  AlgEquiv.ofRingEquiv (f := γ.toRingEquiv) (ge_geo_phi hγ)

@[simp] theorem ge_kap_apply (γ : Ω ≃ₐ[RatFunc K] Ω) (hγ : γ ∈ Geo K Ω) (z : Ω) : kap γ hγ z = γ z := rfl

theorem ge_iota_kap (γ : Ω ≃ₐ[RatFunc K] Ω) (hγ : γ ∈ Geo K Ω) : iota K Ω (kap γ hγ) = γ := by ext; rfl

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
