import Gln.ArtinConjecture.GaloisFields.RealGroups.OrbitDecay.OrthogonalIntegralBound
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 800000
open Matrix MeasureTheory Filter Topology Metric
open scoped ComplexConjugate
noncomputable section
namespace ArtinGaloisProofs.SmoothKernelIntegral
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {N : ℕ}

theorem mnorm_pos (hN : 0 < N) (s : ComplexSquareMatrix₃ N) (hs : s * s.map conj = 1) : 0 < ArtinGalois.KA.entrywiseNorm s := by
  have hne : s ≠ 0 := by
    rintro rfl
    have := congrFun (congrFun hs ⟨0, hN⟩) ⟨0, hN⟩
    simp at this
  obtain ⟨i, j, hij⟩ : ∃ i j, s i j ≠ 0 := by
    by_contra hc
    push_neg at hc
    exact hne (Matrix.ext hc)
  unfold ArtinGalois.KA.entrywiseNorm
  exact lt_of_lt_of_le (norm_pos_iff.2 hij)
    ((Finset.single_le_sum (fun j _ => norm_nonneg (s i j)) (Finset.mem_univ j)).trans
      (Finset.single_le_sum (f := fun i => ∑ j, ‖s i j‖)
        (fun i _ => Finset.sum_nonneg fun _ _ => norm_nonneg _) (Finset.mem_univ i)))

theorem pt_eq {h v : ComplexSquareMatrix₃ N → ℂ} (hrep : ∀ G : ComplexSquareMatrix₃ N, IsUnit G.det → v G = ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction h v G)
    {χ : ComplexSquareMatrix₃ N → ℝ} {S : Set (ComplexMatrixCoords N)} (Y : ComplexSquareMatrix₃ N) (hχ1 : χ Y = 1) (h1 : (1 + Y).det ≠ 0)
    (hK0 : ∀ x ∉ S, CutoffConvolutionKernel χ h (Y, x) = 0) (g : ComplexSquareMatrix₃ N) (hg : IsUnit g.det)
    (o : Matrix.orthogonalGroup (Fin N) ℝ) :
    v ((o : Matrix (Fin N) (Fin N) ℝ).map (algebraMap ℝ ℂ) * (g * (1 + Y))) =
      ∫ x : ComplexMatrixCoords N, CutoffConvolutionKernel χ h (Y, x) * S.indicator (fun x => v (orthogonalToComplex o * g * Matrix.of x)) x := by
  change v (orthogonalToComplex o * (g * (1 + Y))) = _
  have hu : IsUnit (orthogonalToComplex o * (g * (1 + Y))).det := by
    rw [Matrix.det_mul, Matrix.det_mul]
    exact (isUnit_det_complexOrthogonal o).mul (hg.mul (isUnit_iff_ne_zero.2 h1))
  rw [hrep _ hu]
  unfold ArtinGalois.EllipticWhittakerLocal.RightConvolutionAction
  have e : ∀ x : ComplexMatrixCoords N, h (Matrix.of x) * v (orthogonalToComplex o * (g * (1 + Y)) * Matrix.of x) =
      h (Matrix.of x) * v (orthogonalToComplex o * g * (1 + Y) * Matrix.of x) := fun x => by
    rw [← Matrix.mul_assoc (orthogonalToComplex o) g]
  rw [integral_congr_ae (ae_of_all _ e), conv_eq Y hχ1 h1 v (orthogonalToComplex o * g)]
  congr 1; ext x
  by_cases hx : x ∈ S
  · rw [Set.indicator_of_mem hx]
  · rw [hK0 x hx, zero_mul, zero_mul]

theorem F0_int {v : ComplexSquareMatrix₃ N → ℂ} (hv : ContinuousOn v {G | IsUnit G.det}) {S : Set (ComplexMatrixCoords N)} (hS : IsCompact S)
    (hSu : ∀ x ∈ S, IsUnit (Matrix.of x).det) (g : ComplexSquareMatrix₃ N) (hg : IsUnit g.det)
    (μ : Measure (Matrix.orthogonalGroup (Fin N) ℝ)) [IsProbabilityMeasure μ] :
    Integrable (fun q : Matrix.orthogonalGroup (Fin N) ℝ × ComplexMatrixCoords N =>
      S.indicator (fun x => v (orthogonalToComplex q.1 * g * Matrix.of x)) q.2) (μ.prod volume) := by
  have : (volume : Measure (ComplexMatrixCoords N)).IsAddHaarMeasure := Measure.pi.isAddHaarMeasure _
  have hoc : Continuous (orthogonalToComplex (N := N)) :=
    continuous_subtype_val.matrix_map (continuous_algebraMap ℝ ℂ)
  have hm : Continuous fun q : Matrix.orthogonalGroup (Fin N) ℝ × ComplexMatrixCoords N => orthogonalToComplex q.1 * g * Matrix.of q.2 :=
    ((hoc.comp continuous_fst).matrix_mul continuous_const).matrix_mul continuous_snd
  have hcont : ContinuousOn (fun q : Matrix.orthogonalGroup (Fin N) ℝ × ComplexMatrixCoords N => v (orthogonalToComplex q.1 * g * Matrix.of q.2))
      (Set.univ ×ˢ S) := by
    refine hv.comp hm.continuousOn fun q hq => ?_
    show IsUnit (orthogonalToComplex q.1 * g * Matrix.of q.2).det
    rw [Matrix.det_mul, Matrix.det_mul]
    exact ((isUnit_det_complexOrthogonal q.1).mul hg).mul (hSu q.2 hq.2)
  have : IsFiniteMeasureOnCompacts (μ.prod (volume : Measure (ComplexMatrixCoords N))) :=
    Measure.prod.instIsFiniteMeasureOnCompacts _ _
  have hIO := hcont.integrableOn_compact (μ := μ.prod volume) (isCompact_univ.prod hS)
  have e : (fun q : Matrix.orthogonalGroup (Fin N) ℝ × ComplexMatrixCoords N =>
      S.indicator (fun x => v (orthogonalToComplex q.1 * g * Matrix.of x)) q.2) =
      (Set.univ ×ˢ S).indicator (fun q => v (orthogonalToComplex q.1 * g * Matrix.of q.2)) := by
    funext q
    by_cases hq : q.2 ∈ S
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem (Set.mk_mem_prod (Set.mem_univ _) hq)]
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem (fun h' => hq h'.2)]
  rw [e]
  exact hIO.integrable_indicator (MeasurableSet.univ.prod hS.isClosed.measurableSet)

end ArtinGaloisProofs.SmoothKernelIntegral
