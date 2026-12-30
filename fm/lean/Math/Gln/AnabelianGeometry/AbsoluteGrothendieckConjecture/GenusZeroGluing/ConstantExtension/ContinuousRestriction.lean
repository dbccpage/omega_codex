import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.ConstantExtension.AutomorphismRestriction

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia Polynomial
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000

section
variable {k : Type} [Field k] {Ω : Type} [Field Ω] [Algebra k Ω] [Algebra (RatFunc k) Ω]
  [IsScalarTower k (RatFunc k) Ω] [IsAlgClosure (RatFunc k) Ω]
  {K : Type} [Field K] [Algebra k K] {Ω' : Type} [Field Ω'] [Algebra K Ω'] [Algebra (RatFunc K) Ω']
  [IsScalarTower K (RatFunc K) Ω'] [IsAlgClosure (RatFunc K) Ω']
  {ι : Kb k →+* Ω} {ι' : Kb k →+* Ω'}

def bcR (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') :
    Ω ≃ₐ[RatFunc k] Ω := AlgEquiv.ofBijective (closureRestrictAlgHom hι hι' u hv γ) (closureRestrictAlgHom_bijective hι hι' u hv γ)

theorem closureEmbedding_bcR (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') (z : Ω) :
    closureEmbedding hι hι' u hv (bcR hι hι' u hv γ z) = γ (closureEmbedding hι hι' u hv z) := closureEmbedding_closureRestrictFun hι hι' u hv γ z

def closureRestrictHom (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) :
    (Ω' ≃ₐ[RatFunc K] Ω') →* (Ω ≃ₐ[RatFunc k] Ω) where
  toFun := bcR hι hι' u hv
  map_one' := AlgEquiv.ext fun z => (closureEmbedding hι hι' u hv).injective (by rw [closureEmbedding_bcR]; rfl)
  map_mul' γ δ := AlgEquiv.ext fun z => (closureEmbedding hι hι' u hv).injective (by
    rw [closureEmbedding_bcR, AlgEquiv.mul_apply, AlgEquiv.mul_apply, closureEmbedding_bcR, closureEmbedding_bcR])

theorem closureEmbedding_closureRestrictHom (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) (γ : Ω' ≃ₐ[RatFunc K] Ω') (z : Ω) :
    closureEmbedding hι hι' u hv (closureRestrictHom hι hι' u hv γ z) = γ (closureEmbedding hι hι' u hv z) := closureEmbedding_bcR hι hι' u hv γ z

theorem continuous_closureRestrictHom (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) :
    Continuous (closureRestrictHom hι hι' u hv) := by
  apply continuous_of_continuousAt_one
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis (RatFunc k) E
  have hb : ∀ i, (MulAction.stabilizer (Ω' ≃ₐ[RatFunc K] Ω') (closureEmbedding hι hι' u hv ((b i : E) : Ω)) :
      Set (Ω' ≃ₐ[RatFunc K] Ω')) ∈ nhds (1 : Ω' ≃ₐ[RatFunc K] Ω') := fun i =>
    (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.iInter_mem.2 hb) fun σ hσ => hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hσ' : ∀ i, closureRestrictHom hι hι' u hv σ ((b i : E) : Ω) = ((b i : E) : Ω) := fun i =>
    (closureEmbedding hι hι' u hv).injective (by rw [closureEmbedding_closureRestrictHom]; exact Set.mem_iInter.1 hσ i)
  have h := b.ext (f₁ := (closureRestrictHom hι hι' u hv σ).toLinearMap.comp E.val.toLinearMap) (f₂ := E.val.toLinearMap)
    fun i => hσ' i
  exact LinearMap.congr_fun h ⟨x, hx⟩

theorem closureRestrictHom_action_on_constants (hι : IsEmbeddingOverBase k ι) (hι' : IsEmbeddingOverBase K ι') (u : K) {v : K} (hv : v ≠ 0) {E : Type} [Group E]
    (pr : E →* AbsGaloisGroup₂ k) (π : (Ω ≃ₐ[RatFunc k] Ω) →* E)
    (hπ : ∀ (γ : Ω ≃ₐ[RatFunc k] Ω) (s : Kb k), ι (pr (π γ) s) = γ (ι s)) (γ : Ω' ≃ₐ[RatFunc K] Ω') (s : Kb k) :
    ι' (pr (π (closureRestrictHom hι hι' u hv γ)) s) = γ (ι' s) := by
  rw [← closureEmbedding_embedding hι hι' u hv, hπ, closureEmbedding_closureRestrictHom, closureEmbedding_embedding]

end
end
end AbsoluteGrothendieck.GenusZeroProLGluing
