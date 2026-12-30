import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GenusZeroGluing.DecompositionGroups.AutomorphismRestriction

namespace AbsoluteGrothendieck.GenusZeroProLGluing
open AbsoluteGrothendieck.LocalLinesDensityOne (Kb AbsGaloisGroup₂)
open scoped Topology
noncomputable section
set_option autoImplicit false

section
variable {k : Type} [Field k] {K : Type} [Field K] [Algebra k K]
  {Ω : Type} [Field Ω] [Algebra K Ω] [Algebra (RatFunc K) Ω] [IsScalarTower K (RatFunc K) Ω]
  [IsAlgClosure (RatFunc K) Ω] {ι : Kb k →+* Ω}

theorem dn_res_cont (hι : IsEmbeddingOverBase K ι) : Continuous (dn_res hι) := by
  haveI : Algebra.IsAlgebraic (RatFunc K) Ω := IsAlgClosure.isAlgebraic
  haveI : Algebra.IsIntegral (RatFunc K) Ω := Algebra.IsAlgebraic.isIntegral
  apply continuous_of_continuousAt_one _ (continuousAt_def.mpr _)
  intro N hN
  rw [map_one, krullTopology_mem_nhds_one_iff] at hN
  obtain ⟨E, hE, hO⟩ := hN
  let b := Module.finBasis k E
  have hI : (⋂ i, (MulAction.stabilizer (Ω ≃ₐ[RatFunc K] Ω) (ι (b i : Kb k)) : Set (Ω ≃ₐ[RatFunc K] Ω))) ∈ 𝓝 (1 : Ω ≃ₐ[RatFunc K] Ω) :=
    Filter.iInter_mem.2 fun i => (stabilizer_isOpen_of_isIntegral (ι (b i : Kb k))).mem_nhds
      (MulAction.mem_stabilizer_iff.2 (one_smul _ _))
  refine Filter.mem_of_superset hI fun τ hτ => hO ?_
  rw [Set.mem_iInter] at hτ
  have hb : ∀ i, dn_res hι τ (b i : Kb k) = (b i : Kb k) := fun i => ι.injective (by
    rw [dn_res_spec]
    exact MulAction.mem_stabilizer_iff.1 (hτ i))
  rw [SetLike.mem_coe, IntermediateField.mem_fixingSubgroup_iff]
  intro x hx
  have hs := congrArg (fun y : E => (y : Kb k)) (b.sum_repr ⟨x, hx⟩)
  simp only [IntermediateField.coe_sum, IntermediateField.coe_smul] at hs
  rw [← hs, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, hb i]
end

theorem decompositionGroup_eq_closure_group_image : Dcp_Cut := by
  intro k _ _ K _ _ Ω _ _ _ _ _ ι hι σ hσ
  haveI : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
  haveI : IsGalois (RatFunc K) Ω := AbsoluteGrothendieck.LocalLinesDensityOne.Lc.lc_gal (K := K)
  haveI : CompactSpace (Ω ≃ₐ[RatFunc K] Ω) := AbsoluteGrothendieck.LocalLinesDensityOne.Lc.lc_compact (K := K)
  have hc : IsClosed (Set.range (dn_res hι)) := (isCompact_range (dn_res_cont hι)).isClosed
  let H : ClosedSubgroup (AbsGaloisGroup₂ k) :=
    { toSubgroup := (dn_res hι).range
      isClosed' := by rw [← MonoidHom.coe_range] at hc; exact hc }
  have hmem : σ ∈ (IntermediateField.fixedField H.1).fixingSubgroup := by
    rw [IntermediateField.mem_fixingSubgroup_iff]
    intro x hx
    rw [IntermediateField.mem_fixedField_iff] at hx
    have h1 : ∀ τ : Ω ≃ₐ[RatFunc K] Ω, τ (ι x) = ι x := fun τ => by
      have h2 := hx _ ⟨τ, rfl⟩
      rw [← dn_res_spec hι τ x, h2]
    obtain ⟨c, hc⟩ := AbsoluteGrothendieck.LocalLinesDensityOne.Lc.lc_fix_mem (ι x) (dn_alg hι x) h1
    exact hσ x c hc.symm
  rw [InfiniteGalois.fixingSubgroup_fixedField H] at hmem
  obtain ⟨τ, hτ⟩ := MonoidHom.mem_range.1 hmem
  exact ⟨τ, fun s => by rw [← hτ, dn_res_spec]⟩

end
end AbsoluteGrothendieck.GenusZeroProLGluing
