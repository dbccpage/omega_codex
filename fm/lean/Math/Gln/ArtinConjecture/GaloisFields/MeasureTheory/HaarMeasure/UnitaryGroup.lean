import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.UnitaryAveraging
import Gln.ForMathlib.Compatibility.MemLp
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
set_option autoImplicit false
open Matrix MeasureTheory
noncomputable section
namespace ArtinGaloisProofs.UnitaryHaarProbability

lemma compact_unitary (N : ℕ) : IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have hbox : IsCompact (Set.univ.pi fun _ : Fin N => Set.univ.pi fun _ : Fin N => Metric.closedBall (0 : ℂ) 1) :=
    isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall _ _
  refine hbox.of_isClosed_subset ?_ ?_
  · exact isClosed_unitary (R := Matrix (Fin N) (Fin N) ℂ)
  · intro U hU i _ j _
    simpa [Metric.mem_closedBall, dist_zero_right] using entry_norm_bound_of_unitary hU i j

theorem exists_haar_prob {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [MeasurableSpace G] [BorelSpace G] :
    ∃ ν : Measure G, IsProbabilityMeasure ν ∧ ν.IsMulLeftInvariant ∧ ν.IsMulRightInvariant := by
  let μ : Measure G := Measure.haarMeasure ⊤
  haveI hp : IsProbabilityMeasure μ :=
    ⟨by have h := Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts G))
        simpa using h⟩
  refine ⟨μ, hp, inferInstance, ⟨fun g => ?_⟩⟩
  haveI : IsProbabilityMeasure (μ.map (· * g)) :=
    Measure.isProbabilityMeasure_map (measurable_mul_const g).aemeasurable
  have h := Measure.isMulInvariant_eq_smul_of_compactSpace (μ.map (· * g)) μ
  have h1 := congrArg (fun m : Measure G => m Set.univ) h
  simp only [measure_univ, Measure.smul_apply] at h1
  have h2 : Measure.haarScalarFactor (μ.map (· * g)) μ = 1 := by
    simpa [ENNReal.smul_def] using h1.symm
  rw [h, h2, one_smul]

end ArtinGaloisProofs.UnitaryHaarProbability

theorem ArtinGalois.EllipticWhittakerLocal.l2HaarU_holds : ArtinGalois.EllipticWhittakerLocal.L2HaarU := by
  unfold ArtinGalois.EllipticWhittakerLocal.L2HaarU ArtinGalois.EllipticWhittakerLocal.HaarUSt
  intro N _
  haveI : CompactSpace (Matrix.unitaryGroup (Fin N) ℂ) :=
    isCompact_iff_compactSpace.mp (ArtinGaloisProofs.UnitaryHaarProbability.compact_unitary N)
  haveI : BorelSpace (Matrix.unitaryGroup (Fin N) ℂ) := ⟨rfl⟩
  exact ArtinGaloisProofs.UnitaryHaarProbability.exists_haar_prob
