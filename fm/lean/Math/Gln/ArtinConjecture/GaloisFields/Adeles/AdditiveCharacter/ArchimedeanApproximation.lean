import Gln.Functoriality.SmallRank.Statements.JacquetLanglands.Correspondence
import Gln.Functoriality.SmallRank.AutomorphicForms.PoincareSeries.GaussIntegral
import Gln.Functoriality.SmallRank.Adeles.ReductionTheory.ClassGroupAndUnits
import Gln.Functoriality.SmallRank.AutomorphicForms.ConstantTerms.FiniteDifferences
set_option autoImplicit false
set_option linter.unusedSectionVars false
open NumberField IsDedekindDomain Filter Topology
noncomputable section
namespace ArtinGaloisProofs.AdditiveCharacterLocal
variable {k : Type} [Field k] [NumberField k]

theorem norm_alg (w : InfinitePlace k) (a : k) :
    ‖algebraMap k (InfiniteAdeleRing k) a w‖ = w a := by
  rw [InfiniteAdeleRing.algebraMap_apply]
  exact InfinitePlace.Completion.norm_coe (v := w) ((WithAbs.equiv w.1).symm a)

theorem box {y : InfiniteAdeleRing k} {U : Set (InfiniteAdeleRing k)} (hU : U ∈ 𝓝 y) :
    ∃ δ > (0 : ℝ), ∀ z : InfiniteAdeleRing k, (∀ w, ‖z w - y w‖ < δ) → z ∈ U := by
  have hU' : U ∈ 𝓝 (show (w : InfinitePlace k) → w.Completion from y) := hU
  obtain ⟨δ, hδ, hb⟩ := Metric.mem_nhds_iff.1 hU'
  refine ⟨δ, hδ, fun z hz => hb ?_⟩
  show dist (show (w : InfinitePlace k) → w.Completion from z) y < δ
  refine (dist_pi_lt_iff hδ).2 fun w => ?_
  rw [dist_eq_norm]; exact hz w

theorem coverI : ∃ C : ℝ, 0 ≤ C ∧ ∀ z : InfiniteAdeleRing k, ∃ s : 𝓞 k,
    ∀ w, ‖z w - algebraMap k (InfiniteAdeleRing k) (s : k) w‖ ≤ C := by
  classical
  let b := mixedEmbedding.latticeBasis k
  refine ⟨∑ i, ‖b i‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, fun z => ?_⟩
  let m : mixedEmbedding.mixedSpace k := InfiniteAdeleRing.ringEquiv_mixedSpace k z
  have h1 := ZSpan.norm_fract_le b m
  obtain ⟨s, hs⟩ := (mixedEmbedding.mem_span_latticeBasis k).1 (ZSpan.floor b m).2
  refine ⟨s, fun w => ?_⟩
  have e : ZSpan.fract b m = InfiniteAdeleRing.ringEquiv_mixedSpace k
      (z - algebraMap k (InfiniteAdeleRing k) (s : k)) := by
    rw [map_sub, ← InfiniteAdeleRing.mixedEmbedding_eq_algebraMap_comp]
    show m - (ZSpan.floor b m : mixedEmbedding.mixedSpace k) = _
    rw [← hs]; rfl
  by_cases hw : w.IsReal
  · have h3 : ‖(ZSpan.fract b m).1 ⟨w, hw⟩‖ ≤ ‖ZSpan.fract b m‖ :=
      (norm_le_pi_norm _ _).trans (norm_fst_le _)
    have hc : (ZSpan.fract b m).1 ⟨w, hw⟩ = InfinitePlace.Completion.extensionEmbeddingOfIsReal hw
        (z w - algebraMap k (InfiniteAdeleRing k) (s : k) w) := by rw [e]; rfl
    rw [hc] at h3
    have iso := InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hw
    rw [iso.norm_map_of_map_zero (map_zero _)] at h3
    exact h3.trans h1
  · have hw' : w.IsComplex := InfinitePlace.not_isReal_iff_isComplex.1 hw
    have h3 : ‖(ZSpan.fract b m).2 ⟨w, hw'⟩‖ ≤ ‖ZSpan.fract b m‖ :=
      (norm_le_pi_norm _ _).trans (norm_snd_le _)
    have hc : (ZSpan.fract b m).2 ⟨w, hw'⟩ = InfinitePlace.Completion.extensionEmbedding w
        (z w - algebraMap k (InfiniteAdeleRing k) (s : k) w) := by rw [e]; rfl
    rw [hc] at h3
    have iso := InfinitePlace.Completion.isometry_extensionEmbedding w
    rw [iso.norm_map_of_map_zero (map_zero _)] at h3
    exact h3.trans h1

end ArtinGaloisProofs.AdditiveCharacterLocal
