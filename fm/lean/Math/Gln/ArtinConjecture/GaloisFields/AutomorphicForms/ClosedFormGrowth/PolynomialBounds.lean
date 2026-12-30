import Gln.ArtinConjecture.GaloisFields.Statements.ZetaCocycle.DerivativeGrowth
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.FundamentalDomainSlab
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ConeQuotientIntegration.ConeGeometry
set_option autoImplicit false
open NumberField Matrix Complex ArtinGalois.Z
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.z6eta

theorem poly_bd {ι : Type} [Fintype ι] (P : MvPolynomial ι ℂ) :
    ∃ C : ℝ, ∃ D : ℕ, 0 ≤ C ∧ ∀ v : ι → ℂ, ‖MvPolynomial.eval v P‖ ≤ C * (1 + ‖v‖) ^ D := by
  induction P using MvPolynomial.induction_on with
  | C a => exact ⟨‖a‖, 0, norm_nonneg _, fun v => by simp⟩
  | add p q hp hq =>
    obtain ⟨C1, D1, h1, hp⟩ := hp
    obtain ⟨C2, D2, h2, hq⟩ := hq
    refine ⟨C1 + C2, max D1 D2, by positivity, fun v => ?_⟩
    have hv : (1:ℝ) ≤ 1 + ‖v‖ := le_add_of_nonneg_right (norm_nonneg _)
    rw [map_add]
    calc _ ≤ ‖MvPolynomial.eval v p‖ + ‖MvPolynomial.eval v q‖ := norm_add_le _ _
      _ ≤ C1 * (1 + ‖v‖) ^ max D1 D2 + C2 * (1 + ‖v‖) ^ max D1 D2 := add_le_add
          ((hp v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (le_max_left _ _)) h1))
          ((hq v).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hv (le_max_right _ _)) h2))
      _ = _ := by ring
  | mul_X p i hp =>
    obtain ⟨C1, D1, h1, hp⟩ := hp
    refine ⟨C1, D1 + 1, h1, fun v => ?_⟩
    rw [map_mul, MvPolynomial.eval_X, norm_mul, pow_succ, ← mul_assoc]
    have hvi : ‖v i‖ ≤ 1 + ‖v‖ := (norm_le_pi_norm v i).trans (le_add_of_nonneg_left zero_le_one)
    exact mul_le_mul (hp v) hvi (norm_nonneg _) (by positivity)

theorem det_bd {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {b : ℝ} (hb : ∀ i j, ‖M i j‖ ≤ b) :
    ‖M.det‖ ≤ n.factorial * b ^ n := by
  rw [Matrix.det_apply]
  calc _ ≤ ∑ p : Equiv.Perm (Fin n), ‖Equiv.Perm.sign p • ∏ i, M (p i) i‖ := norm_sum_le _ _
    _ ≤ ∑ _p : Equiv.Perm (Fin n), b ^ n := Finset.sum_le_sum fun p _ => by
        rw [Units.smul_def, zsmul_eq_mul, norm_mul]
        have hs : ‖((Equiv.Perm.sign p : ℤ) : ℂ)‖ = 1 := by
          rcases Int.units_eq_one_or (Equiv.Perm.sign p) with h | h <;> simp [h]
        rw [hs, one_mul, norm_prod]
        calc _ ≤ ∏ _i : Fin n, b := Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hb _ _)
          _ = b ^ n := by simp
    _ = _ := by simp [Finset.card_univ, Fintype.card_perm]

theorem det_bd2 {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ i j, ‖M i j‖ ^ 2 ≤ b) :
    ‖M.det‖ ^ 2 ≤ (n.factorial : ℝ) ^ 2 * b ^ n := by
  have h := det_bd M fun i j => Real.le_sqrt_of_sq_le (hb i j)
  calc _ ≤ ((n.factorial : ℝ) * Real.sqrt b ^ n) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h 2
    _ = _ := by rw [mul_pow, ← pow_mul, mul_comm n 2, pow_mul, Real.sq_sqrt b0]

def mv {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) : (ι → ℂ) →L[ℝ] (ι → ℂ) :=
  LinearMap.toContinuousLinearMap (A.mulVecLin.restrictScalars ℝ)

theorem mv_apply {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) (w : ι → ℂ) : mv A w = A *ᵥ w := rfl

theorem mv_norm {ι : Type} [Fintype ι] (A : Matrix ι ι ℂ) {b : ℝ} (b0 : 0 ≤ b) (hb : ∀ i j, ‖A i j‖ ≤ b) :
    ‖mv A‖ ≤ Fintype.card ι * b := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun w => ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [mv_apply]
  simp only [Matrix.mulVec, dotProduct]
  calc _ ≤ ∑ j, ‖A i j * w j‖ := norm_sum_le _ _
    _ ≤ ∑ _j : ι, b * ‖w‖ := Finset.sum_le_sum fun j _ => by
        rw [norm_mul]; exact mul_le_mul (hb i j) (norm_le_pi_norm w j) (norm_nonneg _) b0
    _ = _ := by simp [Finset.card_univ]; ring


variable {K : Type} [Field K] [NumberField K] {N : ℕ}

theorem xi_bd (X : Setup K N) (σ : K →+* ℂ) : ∃ C : ℝ, ∃ D m : ℕ, 0 ≤ C ∧ ∀ (h : GL (Fin N) ℂ) (b b' : ℝ), 0 ≤ b' →
    (∀ i j, ‖h.val i j‖ ≤ b) → (∀ i j, ‖(h⁻¹).val i j‖ ≤ b') →
    ∀ i j, ‖X.ξ σ h i j‖ ≤ C * (1 + b') ^ D * ((N.factorial : ℝ) * b ^ N) ^ m := by
  obtain ⟨ξ', hξ', hw⟩ := X.hw σ
  obtain ⟨m, P, hP⟩ := hw.1
  choose Cp Dp hC0 hCp using fun i j => poly_bd (P i j)
  refine ⟨∑ i, ∑ j, Cp i j, ∑ i, ∑ j, Dp i j, m, Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j,
    fun h b b' b0' hh hh' i j => ?_⟩
  have e1 : X.ξ σ h i j = ξ' h⁻¹ j i := by rw [hξ', inv_inv, transpose_apply]
  have hd : (h⁻¹).val.det * h.val.det = 1 := by
    rw [← det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, det_one]
  have e2 : X.ξ σ h i j = MvPolynomial.eval (fun x => (h⁻¹).val x.1 x.2) (P j i) * h.val.det ^ m := by
    rw [← hP, e1, mul_assoc, ← mul_pow, hd, one_pow, mul_one]
  have hv : ‖(fun x : Fin N × Fin N => (h⁻¹).val x.1 x.2)‖ ≤ b' :=
    (pi_norm_le_iff_of_nonneg b0').2 fun x => hh' x.1 x.2
  have h1 : (1 : ℝ) ≤ 1 + b' := by linarith
  rw [e2, norm_mul, norm_pow]
  refine mul_le_mul ?_ (pow_le_pow_left₀ (norm_nonneg _) (det_bd _ hh) m) (by positivity) ?_
  · refine (hCp j i _).trans (mul_le_mul ?_ ?_ (by positivity) ?_)
    · exact (Finset.single_le_sum (f := fun j' => Cp j j') (fun j' _ => hC0 j j') (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', Cp i' j') (fun i' _ => Finset.sum_nonneg fun j' _ => hC0 i' j')
          (Finset.mem_univ j))
    · refine (pow_le_pow_left₀ (by positivity) (by linarith) _).trans (pow_le_pow_right₀ h1 ?_)
      exact (Finset.single_le_sum (f := fun j' => Dp j j') (fun j' _ => Nat.zero_le _) (Finset.mem_univ i)).trans
        (Finset.single_le_sum (f := fun i' => ∑ j', Dp i' j') (fun i' _ => Nat.zero_le _) (Finset.mem_univ j))
    · exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j
  · exact mul_nonneg (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hC0 i j) (by positivity)

omit [NumberField K] in
theorem map_det_ne (γ : GL (Fin N) K) (σ : K →+* ℂ) : (γ.val.map σ).det ≠ 0 := by
  rw [show γ.val.map σ = σ.mapMatrix γ.val from rfl, ← RingHom.map_det]
  exact (map_ne_zero σ).2 (Matrix.GeneralLinearGroup.det_ne_zero γ)

omit [NumberField K] in
theorem mk_inv (γ : GL (Fin N) K) (σ : K →+* ℂ) :
    ((Matrix.GeneralLinearGroup.mkOfDetNeZero _ (map_det_ne γ σ))⁻¹).val = (γ⁻¹).val.map σ := by
  refine Units.inv_eq_of_mul_eq_one_right ?_
  show γ.val.map σ * _ = 1
  rw [← Matrix.map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one,
    Matrix.map_one _ (map_zero σ) (map_one σ)]

theorem norm_tensor_entry_le (X : Setup K N) : ∃ (C : (K →+* ℂ) → ℝ) (D m : (K →+* ℂ) → ℕ), (∀ σ, 0 ≤ C σ) ∧
    ∀ (γ : GL (Fin N) K) (b b' : ℝ), 0 ≤ b' →
    (∀ σ : K →+* ℂ, ∀ i j, ‖σ (γ.val i j)‖ ≤ b) → (∀ σ : K →+* ℂ, ∀ i j, ‖σ ((γ⁻¹).val i j)‖ ≤ b') →
    ∀ p q, ‖X.tensorRepMatrix (fun σ => γ.val.map σ) p q‖ ≤ ∏ σ, C σ * (1 + b') ^ D σ * ((N.factorial : ℝ) * b ^ N) ^ m σ := by
  choose C D m hC hb using fun σ => xi_bd X σ
  refine ⟨C, D, m, hC, fun γ b b' b0' hγ hγ' p q => ?_⟩
  simp only [Setup.tensorRepMatrix, Matrix.of_apply, norm_prod]
  refine Finset.prod_le_prod₀ (fun σ _ => norm_nonneg _) fun σ _ => ?_
  rw [dif_pos (map_det_ne γ σ)]
  refine hb σ _ b b' b0' (fun i j => ?_) (fun i j => ?_) _ _
  · exact hγ σ i j
  · rw [mk_inv]; exact hγ' σ i j

end ArtinGaloisProofs.z6eta
