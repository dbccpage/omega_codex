import Gln.ArtinConjecture.GaloisFields.LFunctions.WhittakerUnipotentIntegral.UniformBound
set_option autoImplicit false
open MeasureTheory Matrix LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6int2
variable {x : LF}

theorem det_ne {n : ℕ} (M : x.G n) : M.val.det ≠ 0 :=
  ((Matrix.isUnit_iff_isUnit_det _).1 M.isUnit).ne_zero

theorem isCompact_setOf_inK (n m : ℕ) : IsCompact {j : Matrix (Fin n) (Fin n) x.K | InPrincipalCongruenceSubgroup m j} := by
  have e : {j : Matrix (Fin n) (Fin n) x.K | InPrincipalCongruenceSubgroup m j} =
      Set.univ.pi fun a => Set.univ.pi fun b => Metric.closedBall ((1 : Matrix (Fin n) (Fin n) x.K) a b)
        ((x.q : ℝ) ^ (-(m : ℤ))) := by
    ext j
    refine ⟨fun h a _ b _ => ?_, fun h a b => ?_⟩
    · rw [Metric.mem_closedBall, dist_eq_norm]; exact h a b
    · have := h a trivial b trivial
      rwa [Metric.mem_closedBall, dist_eq_norm] at this
  rw [e]
  exact isCompact_univ_pi fun a => isCompact_univ_pi fun b => isCompact_closedBall _ _

variable {k : ℕ} {D : Ms x} {f : x.K → ℂ} {m : ℕ} {Φ : Fn x (k + 1)}

theorem c_bound (hE : IsElementaryFunction D f m Φ) (M : x.G (k + 1)) : ∃ R : ℝ, ∀ c : Fin (k + 1) → x.K, c 0 ≠ 0 →
    Φ (cm c * M.val) ≠ 0 → ∀ i, ‖c i‖ ≤ R := by
  obtain ⟨C₁, hC₁⟩ := (isCompact_setOf_inK (x := x) (k + 1) m).exists_bound_of_continuousOn
    (continuous_id.matrix_det.continuousOn)
  have hQc : Continuous fun j : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K =>
      (fun a => (M.val * j.adjugate) a 0 : Fin (k + 1) → x.K) :=
    continuous_pi fun a => (continuous_const.matrix_mul continuous_id.matrix_adjugate).matrix_elem a 0
  obtain ⟨C₂, hC₂⟩ := (isCompact_setOf_inK (x := x) (k + 1) m).exists_bound_of_continuousOn hQc.continuousOn
  obtain ⟨T, hT⟩ := hE.2.2.1.isCompact.isBounded.subset_closedBall 0
  have hdM : 0 < ‖M.val.det‖ := norm_pos_iff.2 (det_ne M)
  refine ⟨max (T * C₁ / ‖M.val.det‖) (C₂ / ‖M.val.det‖), fun c hc0 hΦ i => ?_⟩
  have hdc : (cm c).det ≠ 0 := norm_ne_zero_iff.1 (by rw [cm_det]; exact norm_ne_zero_iff.2 hc0)
  let g : x.G (k + 1) := GeneralLinearGroup.mkOfDetNeZero (cm c * M.val)
    (by rw [det_mul]; exact mul_ne_zero hdc (det_ne M))
  have hgv : g.val = cm c * M.val := rfl
  obtain ⟨v, t, j, ht, hj, e⟩ := hE.2.2.2.2 g (by rw [hgv]; exact hΦ)
  rw [hgv] at e
  have hft : f t ≠ 0 := by
    rw [e, hE.2.2.2.1 v t j ht hj] at hΦ
    exact right_ne_zero_of_mul hΦ
  have hTt : ‖t‖ ≤ T := by
    have := hT (subset_tsupport f hft)
    simpa using this
  have hJ : ‖j.det‖ ≤ C₁ := hC₁ j hj
  have hQ : ∀ a, ‖(M.val * j.adjugate) a 0‖ ≤ C₂ := fun a =>
    (norm_le_pi_norm (fun a => (M.val * j.adjugate) a 0 : Fin (k + 1) → x.K) a).trans (hC₂ j hj)
  have key : cm c * (M.val * j.adjugate) = j.det • (unip v * dg (n := k + 1) t) := by
    rw [← mul_assoc, e, mul_assoc, Matrix.mul_adjugate, mul_smul_comm, mul_one]
  have hdet : (cm c).det * M.val.det = t * j.det := by
    rw [← det_mul, e, det_mul, det_unip_mul_firstDiagonal]
  have hdj : j.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet; exact mul_ne_zero hdc (det_ne M) hdet
  have hn : ‖c 0‖ * ‖M.val.det‖ = ‖t‖ * ‖j.det‖ := by
    rw [← cm_det c, ← norm_mul, ← norm_mul, hdet]
  have e0 : c 0 * (M.val * j.adjugate) (Fin.last k) 0 = j.det * t := by
    have := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K => A 0 0) key
    simpa [cm_zero_row, unip_mul_dg_column] using this
  have hc0b : ‖c 0‖ ≤ T * C₁ / ‖M.val.det‖ := by
    rw [le_div_iff₀ hdM, hn]
    exact mul_le_mul hTt hJ (norm_nonneg _) ((norm_nonneg _).trans hTt)
  refine Fin.cases (le_max_of_le_left hc0b) (fun a => le_max_of_le_right ?_) i
  have es : (M.val * j.adjugate) a.castSucc 0 + c a.succ * (M.val * j.adjugate) (Fin.last k) 0 = 0 := by
    have := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K => A a.succ 0) key
    simpa [cm_succ_row, unip_mul_dg_column, Fin.succ_ne_zero] using this
  have e2 : c a.succ * (j.det * t) = -(c 0 * (M.val * j.adjugate) a.castSucc 0) := by
    rw [← e0]; linear_combination (c 0) * es
  have hn2 := congrArg norm e2
  rw [norm_neg, norm_mul, norm_mul, norm_mul] at hn2
  have hpos : 0 < ‖j.det‖ * ‖t‖ := mul_pos (norm_pos_iff.2 hdj) (norm_pos_iff.2 ht)
  rw [le_div_iff₀ hdM]
  have h3 : ‖c a.succ‖ * ‖M.val.det‖ * (‖j.det‖ * ‖t‖) = ‖(M.val * j.adjugate) a.castSucc 0‖ * (‖j.det‖ * ‖t‖) := by
    calc _ = ‖c a.succ‖ * (‖j.det‖ * ‖t‖) * ‖M.val.det‖ := by ring
      _ = ‖c 0‖ * ‖M.val.det‖ * ‖(M.val * j.adjugate) a.castSucc 0‖ := by rw [hn2]; ring
      _ = _ := by rw [hn]; ring
  rw [mul_right_cancel₀ hpos.ne' h3]
  exact hQ _

end ArtinGaloisProofs.z6int2
