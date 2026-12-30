import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineQuotient.InertiaClosure

namespace AbsoluteGrothendieck.LocalLinesDensityOne.In
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
noncomputable section
set_option synthInstance.maxHeartbeats 200000
variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem isAlgClosure_algebraicConstants : IsAlgClosure K (AA K Ω) := ⟨ge_closed K Ω, inferInstance⟩

def rsI : Kb K ≃ₐ[K] AA K Ω := by
  have := isAlgClosure_algebraicConstants (K := K) (Ω := Ω)
  exact IsAlgClosure.equiv K (Kb K) (AA K Ω)

def rsι : Kb K →+* Ω := (algebraMap (AA K Ω) Ω).comp (rsI (K := K) (Ω := Ω)).toAlgHom.toRingHom

theorem constantsEmbedding_apply (z : Kb K) : rsι (K := K) (Ω := Ω) z = algebraMap (AA K Ω) Ω (rsI z) := rfl

theorem constantsEmbedding_algebraMap (c : K) : rsι (K := K) (Ω := Ω) (algebraMap K (Kb K) c) = algebraMap K Ω c := by
  rw [constantsEmbedding_apply, AlgEquiv.commutes, ← IsScalarTower.algebraMap_apply]

theorem isAlgebraic_constantsEmbedding (z : Kb K) : IsAlgebraic K (rsι (K := K) (Ω := Ω) z) :=
  mem_algebraicClosure_iff.1 (rsI (K := K) (Ω := Ω) z).2

theorem exists_constantsEmbedding_eq {z : Ω} (hz : IsAlgebraic K z) : ∃ w : Kb K, rsι (K := K) (Ω := Ω) w = z :=
  ⟨rsI.symm ⟨z, mem_algebraicClosure_iff.2 hz⟩, by rw [constantsEmbedding_apply, AlgEquiv.apply_symm_apply]; rfl⟩

def rsA (γ : Ω ≃ₐ[RatFunc K] Ω) : AA K Ω ≃ₐ[K] AA K Ω := by
  have := isAlgClosure_algebraicConstants (K := K) (Ω := Ω)
  exact (γ.restrictScalars K).restrictNormal (AA K Ω)

theorem algebraMap_restrictConstants (γ : Ω ≃ₐ[RatFunc K] Ω) (a : AA K Ω) :
    algebraMap (AA K Ω) Ω (rsA γ a) = γ (algebraMap (AA K Ω) Ω a) := by
  have := isAlgClosure_algebraicConstants (K := K) (Ω := Ω)
  exact AlgEquiv.restrictNormal_commutes (γ.restrictScalars K) (AA K Ω) a

def rsF (γ : Ω ≃ₐ[RatFunc K] Ω) : AbsGaloisGroup₂ K := (rsI.trans (rsA γ)).trans rsI.symm

theorem constantsEmbedding_restrict (γ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb K) : rsι (K := K) (Ω := Ω) (rsF γ z) = γ (rsι z) := by
  rw [constantsEmbedding_apply, constantsEmbedding_apply, ← algebraMap_restrictConstants, rsF, AlgEquiv.trans_apply, AlgEquiv.apply_symm_apply, AlgEquiv.trans_apply]

def rs : (Ω ≃ₐ[RatFunc K] Ω) →* AbsGaloisGroup₂ K where
  toFun := rsF
  map_one' := by
    ext z; apply (rsι (K := K) (Ω := Ω)).injective; rw [constantsEmbedding_restrict]; rfl
  map_mul' γ δ := by
    ext z; apply (rsι (K := K) (Ω := Ω)).injective
    rw [constantsEmbedding_restrict, AlgEquiv.mul_apply, AlgEquiv.mul_apply, constantsEmbedding_restrict, constantsEmbedding_restrict]

theorem constantsRestriction_spec (γ : Ω ≃ₐ[RatFunc K] Ω) (z : Kb K) : rsι (K := K) (Ω := Ω) (rs γ z) = γ (rsι z) := constantsEmbedding_restrict γ z

theorem constantsRestriction_eq_one_iff (γ : Ω ≃ₐ[RatFunc K] Ω) : rs γ = 1 ↔ γ ∈ Geo K Ω := by
  refine ⟨fun h z hz => ?_, fun h => ?_⟩
  · obtain ⟨w, rfl⟩ := exists_constantsEmbedding_eq (Ω := Ω) hz
    rw [← constantsRestriction_spec, h]; rfl
  · ext z; apply (rsι (K := K) (Ω := Ω)).injective
    rw [constantsRestriction_spec]; exact h _ (isAlgebraic_constantsEmbedding z)

theorem continuous_constantsRestriction : Continuous (rs (K := K) (Ω := Ω)) := by
  apply continuous_of_continuousAt_one
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis K E
  have hb : ∀ i, (MulAction.stabilizer (Ω ≃ₐ[RatFunc K] Ω) (rsι (K := K) (Ω := Ω) (b i : E)) :
      Set (Ω ≃ₐ[RatFunc K] Ω)) ∈ nhds (1 : Ω ≃ₐ[RatFunc K] Ω) := fun i =>
    (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.iInter_mem.2 hb) fun σ hσ => hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hσ' : ∀ i, rs σ ((b i : E) : Kb K) = ((b i : E) : Kb K) := fun i =>
    (rsι (K := K) (Ω := Ω)).injective (by rw [constantsRestriction_spec]; exact Set.mem_iInter.1 hσ i)
  have h := b.ext (f₁ := (rs σ).toLinearMap.comp E.val.toLinearMap) (f₂ := E.val.toLinearMap) fun i => hσ' i
  exact LinearMap.congr_fun h ⟨x, hx⟩

end
end AbsoluteGrothendieck.LocalLinesDensityOne.In
