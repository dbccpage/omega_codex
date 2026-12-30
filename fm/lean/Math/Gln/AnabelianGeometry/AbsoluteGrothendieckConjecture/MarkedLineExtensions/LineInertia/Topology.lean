import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MarkedLineExtensions.LineInertia.GroupComparison

namespace AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
open Polynomial
noncomputable section
set_option synthInstance.maxHeartbeats 200000

theorem ge_ev_lc {F L : Type} [Field F] [Field L] [Algebra F L] [Algebra.IsIntegral F L] (z : L) :
    IsLocallyConstant (fun γ : L ≃ₐ[F] L ↦ γ z) := by
  refine (IsLocallyConstant.iff_isOpen_fiber).2 fun w ↦ ?_
  rw [isOpen_iff_forall_mem_open]
  intro γ hγ
  refine ⟨(γ * ·) '' (MulAction.stabilizer (L ≃ₐ[F] L) z : Set (L ≃ₐ[F] L)), ?_,
    (isOpenMap_mul_left γ) _ (stabilizer_isOpen_of_isIntegral z), ⟨1, one_mem _, mul_one γ⟩⟩
  rintro _ ⟨s, hs, rfl⟩
  have hs' : s z = z := hs
  show (γ * s) z = w
  rw [AlgEquiv.mul_apply, hs']
  exact hγ

variable {K : Type} [Field K] {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω]
  [IsScalarTower K (RatFunc K) Ω] [IsAlgClosure (RatFunc K) Ω]

theorem ge_iota_cont : Continuous (iota K Ω) := by
  apply continuous_of_continuousAt_one
  intro U hU
  rw [map_one] at hU
  obtain ⟨E, hE, hEU⟩ := (krullTopology_mem_nhds_one_iff _ _ U).1 hU
  let b := Module.finBasis (RatFunc K) E
  have hb : ∀ i, (MulAction.stabilizer (Ω ≃ₐ[RatFunc (AA K Ω)] Ω) ((b i : E) : Ω) : Set (Ω ≃ₐ[RatFunc (AA K Ω)] Ω)) ∈
      nhds (1 : Ω ≃ₐ[RatFunc (AA K Ω)] Ω) := fun i ↦
    (stabilizer_isOpen_of_isIntegral _).mem_nhds (one_mem _)
  refine Filter.mem_map.2 (Filter.mem_of_superset (Filter.iInter_mem.2 hb) fun σ hσ ↦ hEU ?_)
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hσ' : ∀ i, σ ((b i : E) : Ω) = ((b i : E) : Ω) := fun i ↦ Set.mem_iInter.1 hσ i
  have h := b.ext (f₁ := (iota K Ω σ).toLinearMap.comp E.val.toLinearMap) (f₂ := E.val.toLinearMap)
    fun i ↦ hσ' i
  exact LinearMap.congr_fun h ⟨x, hx⟩

theorem ge_geo_closed : IsClosed (Geo K Ω : Set (Ω ≃ₐ[RatFunc K] Ω)) := by
  have : (Geo K Ω : Set (Ω ≃ₐ[RatFunc K] Ω)) = ⋂ z ∈ {z : Ω | IsAlgebraic K z}, (fun γ : Ω ≃ₐ[RatFunc K] Ω ↦ γ z) ⁻¹' {z} := by
    ext γ; simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_singleton_iff]; exact Iff.rfl
  rw [this]
  exact isClosed_biInter fun z _ ↦ (ge_ev_lc z).isClosed_fiber z

theorem isClosed_setOf_inertia (O : ValuationSubring Ω) :
    IsClosed {γ : Ω ≃ₐ[RatFunc K] Ω | Ine K O γ} := by
  have : {γ : Ω ≃ₐ[RatFunc K] Ω | Ine K O γ} = (Geo K Ω : Set (Ω ≃ₐ[RatFunc K] Ω)) ∩
      ⋂ z : Ω, (fun γ : Ω ≃ₐ[RatFunc K] Ω ↦ γ z) ⁻¹' {w | z ∈ O ↔ w ∈ O} := by
    ext γ; simp only [Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_preimage]; exact Iff.rfl
  rw [this]
  exact ge_geo_closed.inter (isClosed_iInter fun z ↦ isOpen_compl_iff.1 (by rw [← Set.preimage_compl]; exact ge_ev_lc z _))

end
end AbsoluteGrothendieck.LocalLinesDensityOne.LineInertia
