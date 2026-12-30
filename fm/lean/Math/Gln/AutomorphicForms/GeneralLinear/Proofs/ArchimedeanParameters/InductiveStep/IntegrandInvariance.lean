import Gln.AutomorphicForms.GeneralLinear.ArchimedeanParameters.InductiveIdentity
import Gln.AutomorphicForms.GeneralLinear.Proofs.ReductionTheory.Matrices.Main
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.LastRowIntegration.IntegrandComparison
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.RankinSelbergBase.Fubini

open Filter Complex Matrix MeasureTheory
open scoped Classical ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.Proofs₂.LastRowIntegrationFormula

variable {𝕜 : Type} [RCLike 𝕜] {m n : ℕ}

theorem hM : ReductionTheory.St_mat := GeneralLinearForms.Proofs₂.ReductionMatrixProperties.main

theorem last_row_eq (g : GL (Fin m) 𝕜) : ArchimedeanWhittaker.lastRow₃ g = RankinSelbergDefinitions.lastRow₄ g := by
  funext b
  unfold ArchimedeanWhittaker.lastRow₃ RankinSelbergDefinitions.lastRow₄ lastEntry
  rw [Finset.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs <;> rfl

theorem last_row_apply (g : GL (Fin (m + 1)) 𝕜) (b : Fin (m + 1)) : ArchimedeanWhittaker.lastRow₃ g b = g.val (Fin.last m) b := by
  unfold ArchimedeanWhittaker.lastRow₃
  rw [Finset.sum_eq_single (Fin.last m)]
  · simp
  · intro a _ ha
    rw [if_neg]
    intro h
    exact ha (Fin.ext (by simpa using h))
  · simp

theorem addChar_add (a b : 𝕜) : ek (a + b) = ek a * ek b := by
  unfold ek; rw [← Complex.exp_add]; congr 1; rw [map_add]; push_cast; ring
theorem addChar_zero : ek (0 : 𝕜) = 1 := by unfold ek; simp
theorem ek_mul_ek_neg (a : 𝕜) : ek (1 * a) * ek (-1 * a) = 1 := by
  rw [← addChar_add]; simp [addChar_zero]

theorem uni_up (h : m ≤ n) (u : GL (Fin m) 𝕜) (hu : Uni u) : Uni (up h u) :=
  ((hM 𝕜 n).z0 _).2.1.2 (((hM 𝕜 n).up m h u).2.2.1 0 (((hM 𝕜 m).z0 _).2.1.1 hu))

theorem last_row_unipotent_mul (u g : GL (Fin (m + 1)) 𝕜) (hu : Uni u) : ArchimedeanWhittaker.lastRow₃ (u * g) = ArchimedeanWhittaker.lastRow₃ g := by
  funext b
  rw [last_row_apply, last_row_apply, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single (Fin.last m)]
  · rw [hu _ _ le_rfl, if_pos rfl, one_mul]
  · intro c _ hc
    rw [hu _ c (Fin.le_last c), if_neg (Ne.symm hc), zero_mul]
  · simp

theorem lrow_up_mul_eta (a : GL (Fin m) 𝕜) {y : Fin (m + 1) → 𝕜} (hy : y (Fin.last m) ≠ 0) : ArchimedeanWhittaker.lastRow₃ (up m.le_succ a * eta y) = y := by
  funext b
  rw [last_row_apply, Units.val_mul, Matrix.mul_apply, Fin.sum_univ_castSucc]
  simp only [up_lc, upper_left_embedding_last_last, zero_mul, Finset.sum_const_zero, zero_add, one_mul]
  rw [eta_val hy]
  simp [lastRowMatrix₃]

theorem det_upper_left_mul_eta (a : GL (Fin m) 𝕜) {y : Fin (m + 1) → 𝕜} (hy : y (Fin.last m) ≠ 0) :
    (up m.le_succ a * eta y).val.det = a.val.det * y (Fin.last m) := by
  rw [Units.val_mul, Matrix.det_mul, eta_val hy, det_eta]
  have := congrArg Units.val ((hM 𝕜 (m + 1)).up m m.le_succ a).1
  rw [GeneralLinearGroup.val_det_apply, GeneralLinearGroup.val_det_apply] at this
  rw [this]

theorem md_pos {x : 𝕜} (h : x ≠ 0) : 0 < md x := by unfold md; exact pow_pos (norm_pos_iff.2 h) _
theorem mp_mul {x y : 𝕜} (hx : x ≠ 0) (hy : y ≠ 0) (s : ℂ) : mp (x * y) s = mp x s * mp y s := by
  unfold mp
  have : md (x * y) = md x * md y := by unfold md; rw [norm_mul, mul_pow]
  rw [this, Real.log_mul (md_pos hx).ne' (md_pos hy).ne', ← Complex.exp_add]
  congr 1; push_cast; ring
theorem mp_add (t : 𝕜) (a b : ℂ) : mp t (a + b) = mp t a * mp t b := by unfold mp; rw [add_mul, Complex.exp_add]
theorem det_ne (x : GL (Fin m) 𝕜) : x.val.det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 x.isUnit).ne_zero

theorem W_col (h : m < n) (W : GL (Fin n) 𝕜 → ℂ) (hW : IsWhittakerTypeWithGauges 1 W) (a : GL (Fin m) 𝕜) (x : Fin m → 𝕜) (g : GL (Fin n) 𝕜) :
    W (up h.le a * (col m x * g)) = ek (∑ i, ArchimedeanWhittaker.lastRow₃ a i * x i) * W (up h.le a * g) := by
  obtain ⟨c1, c2⟩ := (hM 𝕜 n).cj m h.le a x
  rw [← mul_assoc, c1, mul_assoc, hW.2.1 _ _ ((hM 𝕜 n).col m (a.val *ᵥ x) 0).1.1, ((hM 𝕜 n).col m (a.val *ᵥ x) 0).2.2 0, one_mul]
  congr 2
  rw [last_row_eq]
  by_cases h0 : 0 < m
  · rw [if_pos ⟨h0, h⟩, c2]; rfl
  · have : m = 0 := by omega
    subst this
    simp

section
variable (h : m + 1 ≤ n) (W : GL (Fin n) 𝕜 → ℂ) (W'' : GL (Fin (m + 1)) 𝕜 → ℂ) (Φ : (Fin (m + 1) → 𝕜) → ℂ) (s : ℂ)

def SuccRankIntegrand (g : GL (Fin (m + 1)) 𝕜) : ℂ := archZetaIntegrand h W W'' s g * Φ (ArchimedeanWhittaker.lastRow₃ g)

theorem succRankIntegrand_unipotent_mul (hW : IsWhittakerTypeWithGauges 1 W) (hW'' : IsWhittakerTypeWithGauges (-1) W'') (u g : GL (Fin (m + 1)) 𝕜) (hu : Uni u) : SuccRankIntegrand h W W'' Φ s (u * g) = SuccRankIntegrand h W W'' Φ s g := by
  unfold SuccRankIntegrand archZetaIntegrand
  rw [last_row_unipotent_mul u g hu, map_mul, hW.2.1 _ _ (uni_up h u hu), hW''.2.1 _ _ hu, ((hM 𝕜 n).up (m + 1) h u).2.2.2.1 0, Units.val_mul,
    Matrix.det_mul, det_uni u hu]
  have hc := ek_mul_ek_neg (SymmetricFunctions.sup 0 u)
  simp only [one_mul] at hc ⊢
  linear_combination (W (up h g) * W'' g * mp g.val.det (s - ((n : ℂ) - (m + 1 : ℕ)) / 2) * Φ (ArchimedeanWhittaker.lastRow₃ g)) * hc
end

end GeneralLinearForms.Proofs₂.KernelMeasurableIntegrable
