import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.CellBounds.CharacterBounds

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.CellWordDerivatives
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem v1_bd {x : GL (Fin (n + 1)) 𝕜} (hu : IsUnitaryGL x) (h0 : x.val (Fin.last n) 0 ≠ 0) (h1 : ‖x.val (Fin.last n) 0‖ ≤ 1) {r : ℝ} (hr : ∀ j, ‖cx x j‖ ≤ r) :
    ‖x.val (Fin.last n) 0‖⁻¹ ≤ 1 + n * r ^ 2 := by
  have e : (∑ k, ‖x.val (Fin.last n) k‖ ^ 2 : ℝ) = 1 := by
    have := congrFun (congrFun hu (Fin.last n)) (Fin.last n)
    rw [Matrix.mul_apply] at this
    simp only [Matrix.conjTranspose_apply, RCLike.star_def, RCLike.mul_conj, Matrix.one_apply_eq] at this
    exact_mod_cast this
  rw [Fin.sum_univ_succ] at e
  have e2 : ∀ j : Fin n, ‖x.val (Fin.last n) j.succ‖ ^ 2 ≤ r ^ 2 * ‖x.val (Fin.last n) 0‖ ^ 2 := by
    intro j
    have : x.val (Fin.last n) j.succ = cx x j * x.val (Fin.last n) 0 := by rw [cx]; field_simp
    rw [this, norm_mul, mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (hr j) 2) (sq_nonneg _)
  have e3 := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => e2 j
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at e3
  have p0 : 0 < ‖x.val (Fin.last n) 0‖ := norm_pos_iff.2 h0
  rw [inv_le_iff_one_le_mul₀' p0]
  have c0 : 0 ≤ 1 + n * r ^ 2 := by positivity
  have : ‖x.val (Fin.last n) 0‖ ^ 2 ≤ ‖x.val (Fin.last n) 0‖ := by
    rw [sq]; exact mul_le_of_le_one_left p0.le h1
  nlinarith [mul_le_mul_of_nonneg_right this c0]

theorem supp_bd {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) : ∃ r : ℝ, 0 ≤ r ∧ ∀ ξ, β ξ ≠ 0 → ∀ j, ‖ξ j‖ ≤ r := by
  obtain ⟨r, hr⟩ := hβ.2.isCompact.isBounded.subset_closedBall (0 : Fin n → 𝕜)
  refine ⟨max r 0, le_max_right _ _, fun ξ hξ j => ?_⟩
  have := hr (subset_tsupport _ hξ)
  rw [mem_closedBall_zero_iff] at this
  exact ((norm_le_pi_norm ξ j).trans this).trans (le_max_left _ _)

theorem base (k2 : St_k2) (k3 : SmoothNormPolynomialGrowth) (L : List CharacterEntry) (R : ℝ) {β : (Fin n → 𝕜) → ℂ} (hβ : IsSmoothCompactlySupported β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ M, IsNearExponentList (n + 1) L R M → ∀ φ ∈ NormalisedPrincipalSeries (𝕜 := 𝕜) (n := n) M, ∀ B, PBk 0 φ B → ∀ x, IsUnitaryGL x → ‖TT M φ β x‖ ≤ C * B := by
  obtain ⟨A, rr, hk3⟩ := k3 𝕜 n L R 0
  obtain ⟨K4, hK4⟩ := hβ.1.continuous.bounded_above_of_compact_support hβ.2
  obtain ⟨r, r0, hr⟩ := supp_bd hβ
  refine ⟨|Real.exp ((‖(L.getD n 0).2‖ + R) * (dd 𝕜 * Real.log (1 + n * r ^ 2))) * Real.exp (‖-(n : ℂ) / 2‖ * (dd 𝕜 * Real.log (1 + n * r ^ 2))) *
    (A * (1 + r) ^ rr) * Real.exp (‖(1 / 2 : ℂ)‖ * (dd 𝕜 * Real.log (n.factorial * (1 + r) ^ n))) * K4|, abs_nonneg _, ?_⟩
  intro M hM φ hφ B hB x hx
  have u1 : IsUnitaryGL (1 : GL (Fin n) 𝕜) := by simp [IsUnitaryGL]
  have B0 : 0 ≤ B := (norm_nonneg _).trans (hB [] (by simp) 1 u1)
  by_cases h0 : x.val (Fin.last n) 0 = 0
  · rw [TT, dif_pos h0, norm_zero]; positivity
  by_cases hb : β (cx x) = 0
  · rw [TT, dif_neg h0, hb, mul_zero, norm_zero]; positivity
  have hx1 : HasEntriesBoundedBy 1 x := ((k2 𝕜 (n + 1)).2.1 x x hx hx).1
  have hc := hr _ hb
  have bn := Bn_one_add_chh_of_norm_cx_le h0 hx1 hc
  have v2 := v1_bd hx h0 (hx1 _ _).1 hc
  have c1 : (1 : ℝ) ≤ 1 + n * r ^ 2 := by nlinarith [sq_nonneg r, (Nat.cast_nonneg n : (0 : ℝ) ≤ n), mul_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) (sq_nonneg r)]
  have v3 : ‖x.val (Fin.last n) 0‖ ≤ 1 + n * r ^ 2 := (hx1 _ _).1.trans c1
  have f1 : ‖ch (M.getD n 0) (Units.mk0 _ h0)‖ ≤ Real.exp ((‖(L.getD n 0).2‖ + R) * (dd 𝕜 * Real.log (1 + n * r ^ 2))) := by
    refine (norm_archimedeanChar_le_exp (t := Units.mk0 _ h0) v3 v2 _).trans (Real.exp_le_exp.2 ?_)
    refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg c1))
    have := (hM n (Nat.lt_succ_self n)).2
    have t := norm_sub_norm_le (M.getD n 0).2 (L.getD n 0).2
    linarith
  have f2 := mp_bd h0 v3 v2 (-(n : ℂ) / 2)
  have f3 : ‖φ (chh x)‖ ≤ A * (1 + r) ^ rr * B := by
    have := (hk3 M (fun i hi => hM i (by omega)) φ hφ).2 B (chh x) (1 + r) (by linarith) bn hB [] (by simp) 1 u1
    simpa [wordDerivative] using this
  have dm : (chh x).val.det * (chh x)⁻¹.val.det = 1 := by
    rw [← Matrix.det_mul, ← Units.val_mul, mul_inv_cancel]; simp
  have d0 : (chh x).val.det ≠ 0 := left_ne_zero_of_mul_eq_one dm
  have f4 := mp_bd d0 (det_bd fun a b => (bn a b).1) (by
    have : ‖(chh x).val.det‖⁻¹ = ‖(chh x)⁻¹.val.det‖ := by
      apply inv_eq_of_mul_eq_one_right; rw [← norm_mul, dm, norm_one]
    rw [this]; exact det_bd fun a b => (bn a b).2) (1 / 2)
  have f5 := hK4 (cx x)
  rw [TT, dif_neg h0]
  simp only [norm_mul]
  have g3 := (norm_nonneg _).trans f3
  have g5 := (norm_nonneg _).trans f5
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) B0)
  calc _ ≤ Real.exp ((‖(L.getD n 0).2‖ + R) * (dd 𝕜 * Real.log (1 + n * r ^ 2))) * Real.exp (‖-(n : ℂ) / 2‖ * (dd 𝕜 * Real.log (1 + n * r ^ 2))) *
        (A * (1 + r) ^ rr * B) * Real.exp (‖(1 / 2 : ℂ)‖ * (dd 𝕜 * Real.log (n.factorial * (1 + r) ^ n))) * K4 := by gcongr
    _ = _ := by ring

end GeneralLinearForms.Proofs₂.CellWordDerivatives
