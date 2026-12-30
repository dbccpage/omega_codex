import Gln.ArtinConjecture.GaloisFields.Statements.LocalKernels.InertLocalSupport
import Gln.ForMathlib.Compatibility.MemLp
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.LocalField
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MirabolicCoordinates
variable {x : LocalCorrespondence.LF}

instance borelK : BorelSpace x.K := ⟨rfl⟩

theorem norm_det_le {r : ℕ} (M : Matrix (Fin r) (Fin r) x.K) (h : ∀ i j, ‖M i j‖ ≤ 1) : ‖M.det‖ ≤ 1 := by
  rw [Matrix.det_apply]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg zero_le_one
  intro σ _
  rw [Units.smul_def, zsmul_eq_mul, norm_mul]
  refine mul_le_one₀ (IsUltrametricDist.norm_intCast_le_one _ _) (norm_nonneg _) ?_
  rw [norm_prod]
  exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun i _ => h _ _)

theorem norm_inv_le {r : ℕ} (M : Matrix (Fin r) (Fin r) x.K) (h : ∀ i j, ‖M i j‖ ≤ 1) (hd : ‖M.det‖ = 1) :
    ∀ i j, ‖M⁻¹ i j‖ ≤ 1 := by
  intro i j
  rw [Matrix.inv_def, Matrix.smul_apply, smul_eq_mul, norm_mul, Ring.inverse_eq_inv', norm_inv, hd, inv_one, one_mul,
    Matrix.adjugate_apply]
  apply norm_det_le
  intro a b
  rw [Matrix.updateRow_apply]
  split_ifs
  · rw [Pi.single_apply]; split_ifs <;> simp
  · exact h _ _

theorem mp_box {ι : Type} [Fintype ι] (D : LocalCorrespondence.Ms x) (e : (ι → x.K) ≃+ (ι → x.K)) (he : Continuous e)
    (hs : Continuous e.symm) (h1 : ∀ b : ι → x.K, (∀ t, ‖b t‖ ≤ 1) → ∀ t, ‖e b t‖ ≤ 1)
    (h2 : ∀ b : ι → x.K, (∀ t, ‖b t‖ ≤ 1) → ∀ t, ‖e.symm b t‖ ≤ 1) :
    MeasurePreserving e (Measure.pi fun _ : ι => D.dx) (Measure.pi fun _ : ι => D.dx) := by
  haveI := D.haar
  set μ : Measure (ι → x.K) := Measure.pi fun _ : ι => D.dx
  haveI : μ.IsAddHaarMeasure := by infer_instance
  haveI : (μ.map e).IsAddHaarMeasure := e.isAddHaarMeasure_map μ he hs
  have hc := Measure.isAddLeftInvariant_eq_smul (μ.map e) μ
  set B : Set (ι → x.K) := Set.univ.pi fun _ => Metric.closedBall (0 : x.K) 1
  have hBm : MeasurableSet B := MeasurableSet.univ_pi fun _ => Metric.isClosed_closedBall.measurableSet
  have hpre : e ⁻¹' B = B := by
    ext b
    simp only [B, Set.mem_preimage, Set.mem_univ_pi, Metric.mem_closedBall, dist_zero_right]
    constructor
    · intro hb
      have := h2 (e b) hb
      simpa using this
    · exact h1 b
  have hmap : μ.map e B = μ B := by
    rw [Measure.map_apply he.measurable hBm, hpre]
  have hpos : μ B ≠ 0 := by
    have hsub : (Set.univ.pi fun _ : ι => Metric.ball (0 : x.K) 1) ⊆ B :=
      Set.pi_mono fun _ _ => Metric.ball_subset_closedBall
    have ho : IsOpen (Set.univ.pi fun _ : ι => Metric.ball (0 : x.K) 1) :=
      isOpen_set_pi Set.finite_univ fun _ _ => Metric.isOpen_ball
    have hne : (Set.univ.pi fun _ : ι => Metric.ball (0 : x.K) 1).Nonempty :=
      ⟨0, fun _ _ => Metric.mem_ball_self one_pos⟩
    exact (ne_of_gt ((ho.measure_pos μ hne).trans_le (measure_mono hsub)))
  have htop : μ B ≠ ⊤ :=
    (isCompact_univ_pi fun _ => isCompact_closedBall (0 : x.K) 1).measure_lt_top.ne
  have h1' : (μ.map e).addHaarScalarFactor μ = 1 := by
    have h3 := congrArg (fun ν : Measure (ι → x.K) => ν B) hc
    simp only [Measure.smul_apply, smul_eq_mul] at h3
    rw [hmap] at h3
    have h4 : ((μ.map e).addHaarScalarFactor μ : ENNReal) * μ B = 1 * μ B := by
      rw [one_mul]; exact h3.symm
    have h5 := (ENNReal.mul_left_inj hpos htop).1 h4
    exact_mod_cast h5
  refine ⟨he.measurable, ?_⟩
  rw [hc, h1', one_smul]

end ArtinGaloisProofs.MirabolicCoordinates
