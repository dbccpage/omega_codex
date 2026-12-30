import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.SpectralKernel
set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Topology
open scoped Classical
noncomputable section

namespace ArtinGaloisProofs.CompactSubgroupHaarProbability

variable {G : Type*} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]

theorem eq_of_leftInv [CompactSpace G] (μ' μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ]
    [IsMulLeftInvariant μ'] [IsProbabilityMeasure μ'] : μ' = μ := by
  have h := isMulInvariant_eq_smul_of_compactSpace μ' μ
  have hu := congrArg (fun m : Measure G => m Set.univ) h
  simp only [measure_univ, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, mul_one] at hu
  rw [h]
  rw [show haarScalarFactor μ' μ = 1 by exact_mod_cast hu.symm, one_smul]

theorem inv_eq [CompactSpace G] (μ : Measure G) [IsHaarMeasure μ] [IsProbabilityMeasure μ] : μ.inv = μ := by
  haveI : IsMulRightInvariant μ := ⟨fun g => by
    haveI : IsProbabilityMeasure (μ.map (· * g)) :=
      Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
    exact eq_of_leftInv _ μ⟩
  haveI : IsProbabilityMeasure μ.inv :=
    Measure.isProbabilityMeasure_map measurable_inv.aemeasurable
  exact eq_of_leftInv _ μ

theorem exists_haar [T2Space G] (P : Subgroup G) (hP : IsCompact (P : Set G)) :
    ∃ μ0 : Measure G, IsProbabilityMeasure μ0 ∧ μ0 (P : Set G)ᶜ = 0 ∧
      (∀ p ∈ P, μ0.map (fun g => p * g) = μ0) ∧ μ0.map (fun g => g⁻¹) = μ0 := by
  haveI : CompactSpace P := isCompact_iff_compactSpace.mp hP
  haveI : BorelSpace P := Subtype.borelSpace _
  let ν : Measure P := haarMeasure (⊤ : TopologicalSpace.PositiveCompacts P)
  have hν : IsProbabilityMeasure ν := ⟨by
    simpa [ν] using haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts P))⟩
  have hm : Measurable (Subtype.val : P → G) := measurable_subtype_coe
  refine ⟨ν.map Subtype.val, Measure.isProbabilityMeasure_map hm.aemeasurable, ?_, ?_, ?_⟩
  · rw [Measure.map_apply hm hP.measurableSet.compl]
    have e : Subtype.val ⁻¹' (P : Set G)ᶜ = (∅ : Set P) := Set.eq_empty_of_forall_notMem fun q hq => hq q.2
    rw [e, measure_empty]
  · intro p hp
    rw [Measure.map_map (measurable_const_mul p) hm]
    have e : ν.map (fun q => (⟨p, hp⟩ : P) * q) = ν := map_mul_left_eq_self ν _
    conv_rhs => rw [← e, Measure.map_map hm (measurable_const_mul _)]
    rfl
  · rw [Measure.map_map measurable_inv hm]
    conv_rhs => rw [← inv_eq ν, Measure.inv_def, Measure.map_map hm measurable_inv]
    rfl

end ArtinGaloisProofs.CompactSubgroupHaarProbability

theorem ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.haarPEx_holds : ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.DensityOnCountableFamily.HaarPEx
  intro x n P0 hc
  haveI : BorelSpace (x.G n) := ⟨rfl⟩
  exact ArtinGaloisProofs.CompactSubgroupHaarProbability.exists_haar P0 hc
