import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.BlockDerivativeWords

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeviFunctionalBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.JacquetIntegralConvergence GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {n₁ n₂ : ℕ}

theorem unitary_one_real {n : ℕ} : IsUnitaryGL (1 : GL (Fin n) ℝ) := by simp [IsUnitaryGL]

theorem abs_det_eq_one_of_unitary {n : ℕ} {o : GL (Fin n) ℝ} (ho : IsUnitaryGL o) : |o.val.det| = 1 := by
  have h : o.val.det * o.val.det = 1 := by
    have := congrArg Matrix.det ho
    simpa [Matrix.det_mul, Matrix.det_conjTranspose] using this
  have h2 := congrArg abs h
  rw [abs_mul, abs_one] at h2
  nlinarith [abs_nonneg o.val.det]

theorem uni_det {n : ℕ} {y : GL (Fin n) ℝ} (hy : Uni y) : y.val.det = 1 := by
  rw [Matrix.det_of_upperTriangular (M := y.val) (fun a b hab => by
    have hab' : b < a := hab
    rw [hy a b hab'.le, if_neg hab'.ne'])]
  exact Finset.prod_eq_one fun i _ => by rw [hy i i le_rfl, if_pos rfl]

theorem mp_nrm {n : ℕ} (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ) (hy : Uni y) (ho : IsUnitaryGL o) (s : ℂ) :
    ‖mp (y * dg t * o).val.det s‖ = ∏ i, md (t i).val ^ s.re := by
  rw [GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.mp_norm _ (det_ne _), modulus_real_eq_abs, Units.val_mul, Units.val_mul, Matrix.det_mul, Matrix.det_mul, uni_det hy, one_mul, abs_mul, abs_det_eq_one_of_unitary ho, mul_one]
  simp only [dg, Matrix.det_diagonal, Finset.abs_prod, modulus_real_eq_abs]
  rw [Real.finsetProd_rpow _ _ fun i _ => abs_nonneg _]

theorem prod_md_rpow_mul_pw (n : ℕ) (E : ℕ → ℝ) (c : ℝ) (t : Fin n → ℝˣ) : (∏ i, md (t i).val ^ c) * pw n E t = pw n (fun k => E k + c) t := by
  unfold pw
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Real.rpow_add (md_pos _)]; congr 1; ring

theorem seminormBound_of_le {n N : ℕ} {f : GL (Fin n) ℝ → ℂ} {B B' : ℝ} (h : PBk N f B) (hB : B ≤ B') : PBk N f B' := fun w hw x hx => (h w hw x hx).trans hB
theorem seminormBound_of_order_le {n N N' : ℕ} {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (h : PBk N' f B) (hN : N ≤ N') : PBk N f B := fun w hw x hx => h w (hw.trans hN) x hx
theorem nonneg_of_pbk {n N : ℕ} {f : GL (Fin n) ℝ → ℂ} {B : ℝ} (h : PBk N f B) : 0 ≤ B := (norm_nonneg _).trans (h [] (by simp) 1 unitary_one_real)

theorem secB (k2 : St_k2) (rs : St_rs2) (hp : ConcatenatedPartialIntegralSmooth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂) (e₂ : ℕ → ℝ)
    (K₂ : ℕ) (C₂ : ℝ) (hT : ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₂) L₂, ∀ B, PBk K₂ f B → ∀ (y : GL (Fin n₂) ℝ) (t : Fin n₂ → ℝˣ) (o : GL (Fin n₂) ℝ),
      Uni y → IsUnitaryGL o → ‖Wf μ 1 L₂ f (y * dg t * o)‖ ≤ C₂ * B * pw n₂ e₂ t) :
    ∃ A : ℝ, ∀ G ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk K₂ G B → ∀ x : GL (Fin n₁) ℝ, IsUnitaryGL x → ∀ (y₂ : GL (Fin n₂) ℝ) (t₂ : Fin n₂ → ℝˣ), Uni y₂ →
      ‖ph μ L₂ G (y₂ * dg t₂ * 1) x‖ ≤ C₂ * (A * B) * pw n₂ (fun k => e₂ k + -(n₁ : ℝ) / 2) t₂ := by
  obtain ⟨r1, r2⟩ := rs n₁ n₂ L₁ L₂ h₁ h₂
  obtain ⟨A, r, hA⟩ := r2 K₂
  refine ⟨A, fun G hG B hB x hx y₂ t₂ hy₂ => ?_⟩
  have a5 := (hp μ hμ n₁ n₂ L₁ L₂ h₁ h₂ G hG).2.2.2.2
  have hu : IsUnitaryGL (bl x (1 : GL (Fin n₂) ℝ)) := uk_bl_of_uk hx unitary_one_real
  have hbn : HasEntriesBoundedBy 1 (bl x (1 : GL (Fin n₂) ℝ)) := ((k2 ℝ _).2.1 _ _ hu hu).1
  have s1 := (r1 G hG).2.1 (bl x 1)
  have s2 := hA G hG B hB (bl x 1) 1 le_rfl hbn
  rw [one_pow, mul_one] at s2
  have s3 := hT _ s1 _ s2 y₂ t₂ 1 hy₂ unitary_one_real
  unfold ph
  rw [show bl x (1 : GL (Fin n₂) ℝ) * bl 1 (y₂ * dg t₂ * 1) = bl 1 (y₂ * dg t₂ * 1) * bl x 1 by simp [blockDiag_mul₃], a5, norm_mul, norm_mul,
    mp_nrm y₂ t₂ 1 hy₂ unitary_one_real, GeneralLinearForms.Proofs₂.ModulusPowerProductNorm.mp_norm _ (det_ne _), modulus_real_eq_abs, abs_det_eq_one_of_unitary hx, Real.one_rpow, mul_one, ← prod_md_rpow_mul_pw]
  have e : (-(n₁ : ℂ) / 2).re = -(n₁ : ℝ) / 2 := by simp
  rw [e]
  calc _ ≤ (∏ i, md (t₂ i).val ^ (-(n₁ : ℝ) / 2)) * (C₂ * (A * B) * pw n₂ e₂ t₂) :=
        mul_le_mul_of_nonneg_left s3 (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (md_pos _).le _)
    _ = _ := by ring

theorem partial_seminorm_bound (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (hp : ConcatenatedPartialIntegralSmooth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂)
    (K₁ K₂ : ℕ) (b : GL (Fin n₂) ℝ) (M : ℝ → ℝ)
    (hs : ∀ G ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk K₂ G B → ∀ x : GL (Fin n₁) ℝ, IsUnitaryGL x → ‖ph μ L₂ G b x‖ ≤ M B)
    {F : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hF : F ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) (B : ℝ) (hB : PBk (K₂ + K₁) F B) :
    PBk K₁ (ph μ L₂ F b) (M ((1 + FirstBlockCoefficientSum n₁ n₂) ^ K₁ * B)) := by
  intro w hw x hx
  obtain ⟨G', hG', e, hb⟩ := word k1b k1d hp μ hμ L₁ L₂ h₁ h₂ b w F hF
  rw [e]
  refine hs G' hG' _ (seminormBound_of_le (hb K₂ B (seminormBound_of_order_le hB (by omega))) ?_) x hx
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith [cc_nn (n₁ := n₁) (n₂ := n₂)]) hw) (nonneg_of_pbk hB)

end GeneralLinearForms.Proofs₂.LeviFunctionalBound
