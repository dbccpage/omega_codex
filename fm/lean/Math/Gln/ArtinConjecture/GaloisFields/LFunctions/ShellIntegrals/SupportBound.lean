import Gln.ArtinConjecture.GaloisFields.LFunctions.ShellIntegrals.Coordinates
set_option autoImplicit false
open MeasureTheory Matrix Complex LocalCorrespondence ArtinGalois.AutZ ArtinGalois.Z ArtinGalois.LocalZetaUnfolding Filter Topology
open scoped Classical ENNReal
noncomputable section
namespace ArtinGaloisProofs.ShellIntegralContinuity
variable {x : LF}

theorem norm_det_integralGL {n : ℕ} (kk : RamanujanSelberg.KO x.v n) : ‖kk.1.val.det‖ = 1 :=
  (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (by rw [← ArtinGaloisProofs.GodementJacquetCases.integralGL_eq]; exact kk.2)).2

theorem norm_entry_integralGL_le_one {n : ℕ} (kk : RamanujanSelberg.KO x.v n) (i j : Fin n) : ‖kk.1.val i j‖ ≤ 1 :=
  (SymplecticTransfer.mem_integralGL_iff_norm_det.1 (by rw [← ArtinGaloisProofs.GodementJacquetCases.integralGL_eq]; exact kk.2)).1 i j

instance compactSpaceIntegralGL (n : ℕ) : CompactSpace (RamanujanSelberg.KO x.v n) := isCompact_iff_compactSpace.1 (ArtinGaloisProofs.GodementJacquetCases.integralGL_isCompact₂ n)

theorem det_pw_ne_zero {n : ℕ} (D : Ms x) (a : Fin n → ℤ) : (ArtinGalois.ShellFunctionIntegrals.pw D a).det ≠ 0 := by
  rw [ArtinGalois.ShellFunctionIntegrals.pw, det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => (D.ϖ ^ a i).ne_zero

def UniformizerPowerGL {n : ℕ} (D : Ms x) (a : Fin n → ℤ) : x.G n := GeneralLinearGroup.mkOfDetNeZero _ (det_pw_ne_zero D a)

theorem val_Pg_eq_pw {n : ℕ} (D : Ms x) (a : Fin n → ℤ) : (UniformizerPowerGL D a).val = ArtinGalois.ShellFunctionIntegrals.pw D a := rfl

theorem c_bound_u {k m : ℕ} {D : Ms x} {f : x.K → ℂ} {Φ : Fn x (k + 1)} (hE : IsElementaryFunction D f m Φ) (B δ : ℝ)
    (hδ : 0 < δ) : ∃ R : ℝ, ∀ M : x.G (k + 1), (∀ i l, ‖M.val i l‖ ≤ B) → ‖M.val.det‖ = δ →
    ∀ c : Fin (k + 1) → x.K, c 0 ≠ 0 → Φ (cm c * M.val) ≠ 0 → ∀ i, ‖c i‖ ≤ R := by
  obtain ⟨C₁, hC₁⟩ := (ArtinGaloisProofs.z6int2.isCompact_setOf_inK (x := x) (k + 1) m).exists_bound_of_continuousOn
    (continuous_id.matrix_det.continuousOn)
  have hQc : Continuous fun j : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K =>
      (fun a => j.adjugate a 0 : Fin (k + 1) → x.K) :=
    continuous_pi fun a => continuous_id.matrix_adjugate.matrix_elem a 0
  obtain ⟨C₃, hC₃⟩ := (ArtinGaloisProofs.z6int2.isCompact_setOf_inK (x := x) (k + 1) m).exists_bound_of_continuousOn hQc.continuousOn
  obtain ⟨T, hT⟩ := hE.2.2.1.isCompact.isBounded.subset_closedBall 0
  refine ⟨max (T * C₁ / δ) ((k + 1) * (B * C₃) / δ), fun M hB hδM c hc0 hΦ i => ?_⟩
  have hdM : 0 < ‖M.val.det‖ := hδM ▸ hδ
  have hC₂ : ∀ j : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K, InPrincipalCongruenceSubgroup m j → ∀ a, ‖(M.val * j.adjugate) a 0‖ ≤ (k + 1) * (B * C₃) := by
    intro j hj a
    rw [Matrix.mul_apply]
    refine (norm_sum_le _ _).trans ?_
    have : ∀ l ∈ Finset.univ, ‖M.val a l * j.adjugate l 0‖ ≤ B * C₃ := fun l _ => by
      rw [norm_mul]
      have h1 := hB a l
      have h2 : ‖j.adjugate l 0‖ ≤ C₃ :=
        (norm_le_pi_norm (fun a => j.adjugate a 0 : Fin (k + 1) → x.K) l).trans (hC₃ j hj)
      exact mul_le_mul h1 h2 (norm_nonneg _) ((norm_nonneg _).trans h1)
    refine (Finset.sum_le_sum this).trans ?_
    simp
  have hdc : (cm c).det ≠ 0 := norm_ne_zero_iff.1 (by rw [ArtinGaloisProofs.z6int2.cm_det]; exact norm_ne_zero_iff.2 hc0)
  let g : x.G (k + 1) := GeneralLinearGroup.mkOfDetNeZero (cm c * M.val)
    (by rw [det_mul]; exact mul_ne_zero hdc (ArtinGaloisProofs.z6int2.det_ne M))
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
  have hQ := hC₂ j hj
  have key : cm c * (M.val * j.adjugate) = j.det • (unip v * dg (n := k + 1) t) := by
    rw [← mul_assoc, e, mul_assoc, Matrix.mul_adjugate, mul_smul_comm, mul_one]
  have hdet : (cm c).det * M.val.det = t * j.det := by
    rw [← det_mul, e, det_mul, ArtinGaloisProofs.z6int2.det_unip_mul_firstDiagonal]
  have hdj : j.det ≠ 0 := by
    intro h0; rw [h0, mul_zero] at hdet; exact mul_ne_zero hdc (ArtinGaloisProofs.z6int2.det_ne M) hdet
  have hn : ‖c 0‖ * ‖M.val.det‖ = ‖t‖ * ‖j.det‖ := by
    rw [← ArtinGaloisProofs.z6int2.cm_det c, ← norm_mul, ← norm_mul, hdet]
  have e0 : c 0 * (M.val * j.adjugate) (Fin.last k) 0 = j.det * t := by
    have := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K => A 0 0) key
    simpa [ArtinGaloisProofs.z6int2.cm_zero_row, ArtinGaloisProofs.z6int2.unip_mul_dg_column] using this
  have hc0b : ‖c 0‖ ≤ T * C₁ / δ := by
    rw [← hδM, le_div_iff₀ hdM, hn]
    exact mul_le_mul hTt hJ (norm_nonneg _) ((norm_nonneg _).trans hTt)
  refine Fin.cases (le_max_of_le_left hc0b) (fun a => le_max_of_le_right ?_) i
  have es : (M.val * j.adjugate) a.castSucc 0 + c a.succ * (M.val * j.adjugate) (Fin.last k) 0 = 0 := by
    have := congrArg (fun A : Matrix (Fin (k + 1)) (Fin (k + 1)) x.K => A a.succ 0) key
    simpa [ArtinGaloisProofs.z6int2.cm_succ_row, ArtinGaloisProofs.z6int2.unip_mul_dg_column, Fin.succ_ne_zero] using this
  have e2 : c a.succ * (j.det * t) = -(c 0 * (M.val * j.adjugate) a.castSucc 0) := by
    rw [← e0]; linear_combination (c 0) * es
  have hn2 := congrArg norm e2
  rw [norm_neg, norm_mul, norm_mul, norm_mul] at hn2
  have hpos : 0 < ‖j.det‖ * ‖t‖ := mul_pos (norm_pos_iff.2 hdj) (norm_pos_iff.2 ht)
  rw [← hδM, le_div_iff₀ hdM]
  have h3 : ‖c a.succ‖ * ‖M.val.det‖ * (‖j.det‖ * ‖t‖) = ‖(M.val * j.adjugate) a.castSucc 0‖ * (‖j.det‖ * ‖t‖) := by
    calc _ = ‖c a.succ‖ * (‖j.det‖ * ‖t‖) * ‖M.val.det‖ := by ring
      _ = ‖c 0‖ * ‖M.val.det‖ * ‖(M.val * j.adjugate) a.castSucc 0‖ := by rw [hn2]; ring
      _ = _ := by rw [hn]; ring
  rw [mul_right_cancel₀ hpos.ne' h3]
  exact hQ _

end ArtinGaloisProofs.ShellIntegralContinuity
