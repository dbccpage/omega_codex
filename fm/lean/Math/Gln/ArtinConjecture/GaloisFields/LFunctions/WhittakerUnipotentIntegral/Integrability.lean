import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.Continuity
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6int2
variable {x : LF}

theorem null_zero (D : Ms x) (k : ℕ) :
    ∀ᵐ c ∂(Measure.pi fun _ : Fin (k + 1) => D.dx), c ∈ {c : Fin (k + 1) → x.K | c 0 ≠ 0} := by
  have := D.haar
  rw [ae_iff]
  simp only [Set.mem_ofPred_eq, not_not]
  exact Measure.pi_hyperplane _ 0 0

theorem integ {k : ℕ} {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 1)} (hE : IsElementaryFunction D f m Φ)
    (M : x.G (k + 1)) :
    Integrable (fun c => Φ (cm c * M.val)) (Measure.pi fun _ => D.dx) := by
  have := D.haar
  obtain ⟨R, hR⟩ := c_bound hE M
  obtain ⟨C, hC⟩ := hE.2.1.continuous.bounded_above_of_compact_support hE.2.2.1
  have hC0 : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  set B : Set (Fin (k + 1) → x.K) := Set.univ.pi fun _ => Metric.closedBall (0 : x.K) R with hB
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hBf : (Measure.pi fun _ : Fin (k + 1) => D.dx) B ≠ ⊤ := by
    rw [hB, Measure.pi_pi]
    exact (ENNReal.prod_lt_top fun i _ => (isCompact_closedBall (0 : x.K) R).measure_lt_top).ne
  have hae := null_zero D k
  have hmeas : AEStronglyMeasurable (fun c => Φ (cm c * M.val)) (Measure.pi fun _ => D.dx) := by
    have h := (F_cont hE M).aestronglyMeasurable (μ := Measure.pi fun _ => D.dx)
      (isOpen_ne_fun (continuous_apply 0) continuous_const).measurableSet
    rwa [Measure.restrict_eq_self_of_ae_mem hae] at h
  refine Integrable.mono' (g := B.indicator fun _ => C) ?_ hmeas ?_
  · exact (integrable_indicator_iff hBm).2 (integrableOn_const hBf)
  · filter_upwards [hae] with c hc
    by_cases h0 : Φ (cm c * M.val) = 0
    · rw [h0, norm_zero]
      exact Set.indicator_nonneg (fun _ _ => hC0) c
    · have hcB : c ∈ B := fun i _ => by
        rw [Metric.mem_closedBall, dist_zero_right]; exact hR c hc h0 i
      rw [Set.indicator_of_mem hcB]
      have hdc : (cm c * M.val).det ≠ 0 := by
        rw [det_mul]
        exact mul_ne_zero (norm_ne_zero_iff.1 (by rw [cm_det]; exact norm_ne_zero_iff.2 hc)) (det_ne M)
      exact phi_bound hE hC hC0 (GeneralLinearGroup.mkOfDetNeZero (cm c * M.val) hdc)

end ArtinGaloisProofs.z6int2

theorem ArtinGalois.LocalZetaUnfolding.int2_holds : ArtinGalois.LocalZetaUnfolding.CompanionIntegrable := by
  unfold ArtinGalois.LocalZetaUnfolding.CompanionIntegrable
  intro x n D f m Φ M hn hE
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  exact ArtinGaloisProofs.z6int2.integ hE M
