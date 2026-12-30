import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.IwasawaBounds.LowerLeftBlock

open Matrix
noncomputable section
namespace GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}
variable {m : ℕ} {X y o : GL (Fin n) 𝕜} {x τ : Fin n → 𝕜ˣ} {ρ : ℝ}

theorem dg_inv_mul_apply (x : Fin n → 𝕜ˣ) (X : GL (Fin n) 𝕜) (a b : Fin n) : ((dg x)⁻¹ * X).val a b = ((x a).val)⁻¹ * X.val a b := by
  rw [diagonalUnit_inv₇, torusDiag_mul_val_apply]; simp

theorem TorusHeightSetup.dec (S : TorusHeightSetup m X y o x τ ρ) : (dg x)⁻¹ * X = ((dg x)⁻¹ * y * dg x) * dg (x⁻¹ * τ) * o := by
  rw [S.eq, ← torusDiag_mul, ← diagonalUnit_inv₇]; group

theorem TorusHeightSetup.uy' (S : TorusHeightSetup m X y o x τ ρ) : Uni ((dg x)⁻¹ * y * dg x) := by
  intro a b hab
  rw [mul_dg_apply, dg_inv_mul_apply, S.uy a b hab]
  split_ifs with h
  · subst h; simp
  · simp

theorem TorusHeightSetup.N0 (S : TorusHeightSetup m X y o x τ ρ) (a b : Fin n) (h : ¬ (m ≤ a.val ∧ 0 < b.val ∧ b.val < m)) : (((dg x)⁻¹ * X).val - 1) a b = 0 := by
  rw [Matrix.sub_apply, dg_inv_mul_apply]
  by_cases hab : a = b
  · subst hab; rw [S.dd, Matrix.one_apply_eq, inv_mul_cancel₀ (x a).ne_zero, sub_self]
  · rw [S.zz a b hab h, Matrix.one_apply_ne hab]; simp

theorem TorusHeightSetup.inv' (S : TorusHeightSetup m X y o x τ ρ) : (((dg x)⁻¹ * X)⁻¹).val = 1 - (((dg x)⁻¹ * X).val - 1) := by
  apply Units.inv_eq_of_mul_eq_one_right
  have hN : (((dg x)⁻¹ * X).val - 1) * (((dg x)⁻¹ * X).val - 1) = 0 := by
    ext a b
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun c _ => ?_
    by_cases hc : c.val < m
    · rw [S.N0 c b (by omega), mul_zero]
    · rw [S.N0 a c (by omega), zero_mul]
  generalize ((dg x)⁻¹ * X).val = Z at hN ⊢
  have : Z * (1 - (Z - 1)) = 1 - (Z - 1) * (Z - 1) := by noncomm_ring
  rw [this, hN, sub_zero]

theorem TorusHeightSetup.inv_ent (S : TorusHeightSetup m X y o x τ ρ) (a b : Fin n) : (((dg x)⁻¹ * X)⁻¹).val a b = if a = b then 1 else -(((x a).val)⁻¹ * X.val a b) := by
  rw [S.inv', Matrix.sub_apply, Matrix.sub_apply, dg_inv_mul_apply]
  split_ifs with h
  · subst h; rw [S.dd, Matrix.one_apply_eq, inv_mul_cancel₀ (x a).ne_zero]; ring
  · rw [Matrix.one_apply_ne h]; ring

theorem TorusHeightSetup.bn' (S : TorusHeightSetup m X y o x τ ρ) (C : ℝ) (hC : 1 ≤ C) (h : ∀ a b : Fin n, a ≠ b → ‖((x a).val)⁻¹ * X.val a b‖ ≤ C) : HasEntriesBoundedBy C ((dg x)⁻¹ * X) := by
  intro a b
  constructor
  · rw [dg_inv_mul_apply]
    by_cases hab : a = b
    · subst hab; rw [S.dd, inv_mul_cancel₀ (x a).ne_zero]; simpa using hC
    · exact h a b hab
  · have : ((dg x)⁻¹ * X).inv a b = _ := S.inv_ent a b
    rw [this]
    split_ifs with hab
    · simpa using hC
    · rw [norm_neg]; exact h a b hab

theorem TorusHeightSetup.H (hB : ArchimedeanWhittakerIntegrals.BlockLowerTriangularMinors) (hc : ArchimedeanWhittakerIntegrals.St_cc) (hG : IwasawaMaximalMinorBound) (S : TorusHeightSetup m X y o x τ ρ) : HasEntriesBoundedBy (n.factorial * ρ ^ (n * n)) ((dg x)⁻¹ * X) := by
  have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos
  have h2 : (1 : ℝ) ≤ ρ ^ (n * n) := one_le_pow₀ S.rho
  refine S.bn' _ (by nlinarith) fun a b hab => ?_
  by_cases h : m ≤ a.val ∧ 0 < b.val ∧ b.val < m
  · rw [norm_mul, norm_inv, inv_mul_le_iff₀ (norm_pos_iff.2 (x a).ne_zero), mul_comm]
    exact S.ent hB hc hG a b h.1 h.2.2
  · rw [S.zz a b hab h]; simp; positivity

theorem TorusHeightSetup.bnX (S : TorusHeightSetup m X y o x τ ρ) (h B : ℝ) (hx : ∀ l, ‖(x l).val‖ ≤ h ∧ ‖(x l).val‖⁻¹ ≤ h) (h1 : 1 ≤ h) (hB1 : 1 ≤ B)
    (hB : ∀ a b : Fin n, a ≠ b → ‖X.val a b‖ ≤ B) : HasEntriesBoundedBy ((h * B) ^ 2) X := by
  have e1 : h ≤ (h * B) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hB1), mul_self_nonneg (h * B - 1)]
  have e2 : B ≤ (h * B) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hB1), mul_self_nonneg (h * B - 1)]
  intro a b
  constructor
  · by_cases hab : a = b
    · subst hab; rw [S.dd]; exact (hx a).1.trans e1
    · exact (hB a b hab).trans e2
  · have e3 : X⁻¹ = ((dg x)⁻¹ * X)⁻¹ * dg x⁻¹ := by rw [← diagonalUnit_inv₇]; group
    have e4 : X.inv a b = (((dg x)⁻¹ * X)⁻¹ * dg x⁻¹).val a b := by rw [← e3]; rfl
    rw [e4, mul_dg_apply, S.inv_ent]
    have e5 : ‖((x⁻¹ b : 𝕜ˣ)).val‖ ≤ h := by simpa using (hx b).2
    split_ifs with hab
    · rw [one_mul]; exact e5.trans e1
    · rw [norm_mul, norm_neg, norm_mul, norm_inv]
      have := hB a b hab
      have h3 := (hx a).2
      calc _ ≤ h * B * h := by gcongr
        _ ≤ (h * B) ^ 2 := by nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hB1), mul_pos (by linarith : 0 < h) (by linarith : 0 < h)]

end GeneralLinearForms.Proofs₂.IwasawaDecompositionBounds
