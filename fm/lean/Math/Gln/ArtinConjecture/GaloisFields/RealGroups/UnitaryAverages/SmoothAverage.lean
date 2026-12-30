import Gln.ArtinConjecture.GaloisFields.RealGroups.ArchimedeanTestFunction.UnitaryAveraging
import Gln.ArtinConjecture.GaloisFields.RealGroups.UnitaryAverages.ParametricIntegralSmooth
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Topology.Algebra.Star.Unitary
import Mathlib.RingTheory.Finiteness.Subalgebra
import Mathlib.Topology.Instances.Matrix
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Matrix MeasureTheory
open scoped ComplexConjugate ContDiff
noncomputable section
namespace ArtinGaloisProofs.a5x_avg2
abbrev UnitaryMatrixGroup₃ (N : ℕ) := Matrix.unitaryGroup (Fin N) ℂ
section nrm
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

instance borelSpace_unitaryGroup (N : ℕ) : BorelSpace (UnitaryMatrixGroup₃ N) := ⟨rfl⟩

lemma isCompact_unitaryGroup (N : ℕ) : IsCompact (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
  have hcl : IsClosed (Matrix.unitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) := by
    have hf : (fun u : Matrix (Fin N) (Fin N) ℂ => (star u * u, u * star u)) ⁻¹' {(1, 1)} =
        (unitary (Matrix (Fin N) (Fin N) ℂ) : Set (Matrix (Fin N) (Fin N) ℂ)) := by
      ext u; simp [Unitary.mem_iff]
    rw [← hf]
    have hc : Continuous (fun u : Matrix (Fin N) (Fin N) ℂ => (star u * u, u * star u)) := by
      exact (continuous_id.matrix_conjTranspose.matrix_mul continuous_id).prodMk
        (continuous_id.matrix_mul continuous_id.matrix_conjTranspose)
    exact isClosed_singleton.preimage hc
  apply Metric.isCompact_of_isClosed_isBounded hcl
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, fun A hA => ?_⟩
  rw [mem_closedBall_zero_iff]
  exact entrywise_sup_norm_bound_of_unitary hA

instance compactSpace_unitaryGroup (N : ℕ) : CompactSpace (UnitaryMatrixGroup₃ N) := isCompact_iff_compactSpace.mp (isCompact_unitaryGroup N)
end nrm
instance compactSpace_unitaryGroup_alt (N : ℕ) : CompactSpace (UnitaryMatrixGroup₃ N) := isCompact_iff_compactSpace.mp (by exact isCompact_unitaryGroup N)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace

lemma isUnit_det_unitaryGroup {N : ℕ} (k : UnitaryMatrixGroup₃ N) : IsUnit (k : Matrix (Fin N) (Fin N) ℂ).det := by
  have h : star (k : Matrix (Fin N) (Fin N) ℂ) * (k : Matrix (Fin N) (Fin N) ℂ) = 1 := Unitary.star_mul_self_of_mem k.2
  have h2 := congrArg Matrix.det h
  rw [det_mul, det_one, mul_comm] at h2
  exact isUnit_iff_exists_inv.2 ⟨_, h2⟩

lemma isUnit_det_mul_unitaryGroup {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ} (hg : IsUnit g.det) (k : UnitaryMatrixGroup₃ N) : IsUnit (g * (k : Matrix (Fin N) (Fin N) ℂ)).det := by
  rw [det_mul]; exact hg.mul (isUnit_det_unitaryGroup k)

lemma not_isUnit_det_mul_unitaryGroup {N : ℕ} {g : Matrix (Fin N) (Fin N) ℂ} (hg : ¬ IsUnit g.det) (k : UnitaryMatrixGroup₃ N) :
    ¬ IsUnit (g * (k : Matrix (Fin N) (Fin N) ℂ)).det := by
  intro h
  rw [det_mul] at h
  exact hg (isUnit_of_mul_isUnit_left h)

lemma principalSeries_unitaryAverage {N : ℕ} (l : Fin N → ℤ) (ν : Measure (UnitaryMatrixGroup₃ N)) (α : UnitaryMatrixGroup₃ N → ℂ) (v : Matrix (Fin N) (Fin N) ℂ → ℂ)
    (hv : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l v) : ArtinGalois.EllipticWhittakerLocal.IsInPrincipalSeries l (ArtinGalois.EllipticWhittakerLocal.unitaryGroupAverage ν α v) := by
  intro b g hb hbu hgu
  simp only [ArtinGalois.EllipticWhittakerLocal.unitaryGroupAverage]
  rw [← integral_const_mul]
  congr 1
  funext k
  rw [mul_assoc b g, hv b (g * (k : Matrix (Fin N) (Fin N) ℂ)) hb hbu (isUnit_det_mul_unitaryGroup hgu k), mul_assoc]

lemma contDiff_matrix_mul {N : ℕ} : ContDiff ℝ ∞ (fun p : Matrix (Fin N) (Fin N) ℂ × Matrix (Fin N) (Fin N) ℂ => p.1 * p.2) := by
  refine contDiff_pi.2 fun i => contDiff_pi.2 fun j => ?_
  simp only [Matrix.mul_apply]
  exact ContDiff.sum fun l _ => (contDiff_pi.1 (contDiff_pi.1 contDiff_fst i) l).mul
    (contDiff_pi.1 (contDiff_pi.1 contDiff_snd l) j)

lemma isOpen_GL (N : ℕ) : IsOpen {g : Matrix (Fin N) (Fin N) ℂ | IsUnit g.det} := by
  have hc : Continuous (fun g : Matrix (Fin N) (Fin N) ℂ => g.det) := by exact continuous_id.matrix_det
  exact Units.isOpen.preimage hc

lemma smooth_avg {N : ℕ} (ν : Measure (UnitaryMatrixGroup₃ N)) [IsFiniteMeasure ν] (α : UnitaryMatrixGroup₃ N → ℂ) (hα : Continuous α)
    (v : Matrix (Fin N) (Fin N) ℂ → ℂ) (hv : ContDiffOn ℝ ∞ v {g | IsUnit g.det}) :
    ContDiffOn ℝ ∞ (ArtinGalois.EllipticWhittakerLocal.unitaryGroupAverage ν α v) {g | IsUnit g.det} := by
  have hW : IsOpen {p : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × ℂ) | IsUnit (p.1 * p.2.1).det} := by
    have hc : Continuous (fun p : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × ℂ) => (p.1 * p.2.1).det) := by
      exact (continuous_fst.matrix_mul continuous_snd.fst).matrix_det
    exact Units.isOpen.preimage hc
  have hΨ : ContDiffOn ℝ ∞ (fun p : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × ℂ) => v (p.1 * p.2.1) * p.2.2)
      {p : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × ℂ) | IsUnit (p.1 * p.2.1).det} := by
    have hm : ContDiff ℝ ∞ (fun p : Matrix (Fin N) (Fin N) ℂ × (Matrix (Fin N) (Fin N) ℂ × ℂ) => p.1 * p.2.1) :=
      contDiff_matrix_mul.comp (contDiff_fst.prodMk contDiff_snd.fst)
    exact (hv.comp hm.contDiffOn fun p hp => hp).mul contDiff_snd.snd.contDiffOn
  exact contDiffOn_parametricIntegral (by exact compactSpace_unitaryGroup N) (by exact (borelSpace_unitaryGroup N).opensMeasurable)
    (by
      haveI : SecondCountableTopology (Matrix (Fin N) (Fin N) ℂ) := by
        exact (inferInstance : SecondCountableTopology (Fin N → Fin N → ℂ))
      exact inferInstance) ν (ι := fun k : UnitaryMatrixGroup₃ N => ((k : Matrix (Fin N) (Fin N) ℂ), α k)) (continuous_subtype_val.prodMk hα)
    (isOpen_GL N) hW (fun g hg k => isUnit_det_mul_unitaryGroup hg k) hΨ

end ArtinGaloisProofs.a5x_avg2
