import Gln.ArtinConjecture.GaloisFields.TraceFormula.InertOrbitalIntegral.BoxMeasurePreserving
set_option autoImplicit false
open MeasureTheory Topology Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.MirabolicCoordinates
variable {x : LocalCorrespondence.LF}

theorem norm_one_le {r : ℕ} (i j : Fin r) : ‖(1 : Matrix (Fin r) (Fin r) x.K) i j‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

theorem norm_eq_one_of_sub {z : x.K} (h : ‖z - 1‖ < 1) : ‖z‖ = 1 := by
  have h1 : ‖z - 1‖ ≠ ‖(1 : x.K)‖ := by rw [norm_one]; exact h.ne
  have := IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h1
  rw [sub_add_cancel, norm_one] at this
  rw [this]; exact max_eq_right h.le

theorem exists_V {r : ℕ} (U : Set (Matrix (Fin r) (Fin r) x.K)) (hU : U ∈ 𝓝 1) :
    ∃ V : Set (Matrix (Fin r) (Fin r) x.K), V ⊆ U ∧ V ∈ 𝓝 1 ∧ IsCompact V ∧ (∀ p ∈ V, ∀ q ∈ V, p * q ∈ V) ∧
      ∀ p ∈ V, (∀ i j, ‖p i j‖ ≤ 1) ∧ ‖p.det‖ = 1 := by
  let P := Fin r → Fin r → x.K
  let o : P := (1 : Matrix (Fin r) (Fin r) x.K)
  obtain ⟨ε, hε, hsub⟩ := (Metric.nhds_basis_closedBall (x := o)).mem_iff.1 hU
  set δ : ℝ := min ε (1 / 2) with hδ
  have hδ0 : 0 < δ := lt_min hε (by norm_num)
  have hδ1 : δ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hδε : δ ≤ ε := min_le_left _ _
  have hball : ∀ (p : P) (d : ℝ), 0 ≤ d →
      (p ∈ Metric.closedBall o d ↔ ∀ i j, ‖p i j - (1 : Matrix (Fin r) (Fin r) x.K) i j‖ ≤ d) := by
    intro p d hd
    rw [Metric.mem_closedBall, dist_pi_le_iff hd]
    refine forall_congr' fun i => ?_
    rw [dist_pi_le_iff hd]
    refine forall_congr' fun j => ?_
    rw [dist_eq_norm]
  let V : Set (Matrix (Fin r) (Fin r) x.K) :=
    {p | (∀ i j, ‖p i j - (1 : Matrix (Fin r) (Fin r) x.K) i j‖ ≤ δ) ∧ ‖p.det‖ = 1}
  have hdetc : Continuous fun p : Matrix (Fin r) (Fin r) x.K => p.det := Continuous.matrix_det continuous_id
  refine ⟨V, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    apply hsub
    exact (hball p ε hε.le).2 fun i j => (hp.1 i j).trans hδε
  · have h1 : {p : Matrix (Fin r) (Fin r) x.K | ∀ i j, ‖p i j - (1 : Matrix (Fin r) (Fin r) x.K) i j‖ ≤ δ} ∈
        𝓝 (1 : Matrix (Fin r) (Fin r) x.K) := by
      have := Metric.closedBall_mem_nhds o hδ0
      filter_upwards [this] with p hp
      exact (hball p δ hδ0.le).1 hp
    have h2 : {p : Matrix (Fin r) (Fin r) x.K | ‖p.det‖ = 1} ∈ 𝓝 (1 : Matrix (Fin r) (Fin r) x.K) := by
      have hc : Filter.Tendsto (fun p : Matrix (Fin r) (Fin r) x.K => p.det) (𝓝 1) (𝓝 1) := by
        simpa using hdetc.tendsto (1 : Matrix (Fin r) (Fin r) x.K)
      have hb : Metric.ball (1 : x.K) 1 ∈ 𝓝 (1 : x.K) := Metric.ball_mem_nhds _ one_pos
      filter_upwards [hc hb] with p hp
      have : ‖p.det - 1‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
      exact norm_eq_one_of_sub this
    exact Filter.inter_mem h1 h2
  · have hK : IsCompact (Metric.closedBall o δ) := isCompact_closedBall o δ
    have hcl : IsClosed {p : Matrix (Fin r) (Fin r) x.K | ‖p.det‖ = 1} :=
      isClosed_eq (continuous_norm.comp hdetc) continuous_const
    have heq : V = (Metric.closedBall o δ : Set P) ∩ {p : Matrix (Fin r) (Fin r) x.K | ‖p.det‖ = 1} := by
      ext p
      exact and_congr (hball p δ hδ0.le).symm Iff.rfl
    rw [heq]
    exact hK.inter_right hcl
  · intro p hp q hq
    refine ⟨fun i j => ?_, ?_⟩
    · have e : (p * q) i j - (1 : Matrix (Fin r) (Fin r) x.K) i j =
          ((p - 1) i j + (q - 1) i j) + ((p - 1) * (q - 1)) i j := by
        have : p * q - 1 = (p - 1) + (q - 1) + (p - 1) * (q - 1) := by noncomm_ring
        rw [← Matrix.sub_apply, this, Matrix.add_apply, Matrix.add_apply]
      rw [e]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
      · refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
        · rw [Matrix.sub_apply]; exact hp.1 i j
        · rw [Matrix.sub_apply]; exact hq.1 i j
      · rw [Matrix.mul_apply]
        apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hδ0.le
        intro k _
        rw [norm_mul, Matrix.sub_apply, Matrix.sub_apply]
        calc ‖p i k - (1 : Matrix (Fin r) (Fin r) x.K) i k‖ * ‖q k j - (1 : Matrix (Fin r) (Fin r) x.K) k j‖
            ≤ δ * 1 := mul_le_mul (hp.1 i k) ((hq.1 k j).trans hδ1) (norm_nonneg _) hδ0.le
          _ = δ := mul_one δ
    · rw [Matrix.det_mul, norm_mul, hp.2, hq.2, mul_one]
  · intro p hp
    refine ⟨fun i j => ?_, hp.2⟩
    have e : p i j = (p i j - (1 : Matrix (Fin r) (Fin r) x.K) i j) + (1 : Matrix (Fin r) (Fin r) x.K) i j := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ((hp.1 i j).trans hδ1) (norm_one_le i j))

end ArtinGaloisProofs.MirabolicCoordinates
