import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InductionInStages.PartialSeminormBound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.LeviFunctionalBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg GeneralLinearForms.JacquetFunctionals GeneralLinearForms.Proofs₂.JacquetIntegralConvergence GeneralLinearForms.Proofs₂.SmoothFunctionsOfMatrixEntries

variable {n₁ n₂ : ℕ}

theorem mp_inv (x : ℝ) (s : ℂ) : mp x (s / 2) * mp x (-s / 2) = 1 := by
  simp only [mp, ← Complex.exp_add]
  rw [show s / 2 * (Real.log (md x) : ℂ) + -s / 2 * (Real.log (md x) : ℂ) = 0 by ring, Complex.exp_zero]

theorem LQ_mul_right (μ : Measure ℝ) (L₁ L₂ : List CharacterEntry) (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g o : GL (Fin (n₁ + n₂)) ℝ) :
    BlockJacquetFunctional μ L₁ L₂ f (g * o) = BlockJacquetFunctional μ L₁ L₂ (fun x => f (x * o)) g := by
  unfold BlockJacquetFunctional ArchimedeanRankinSelberg.P2
  simp only [mul_assoc]

theorem LQ_linear (μ : Measure ℝ) (L₁ L₂ : List CharacterEntry) (c : ℂ) (G G' : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g : GL (Fin (n₁ + n₂)) ℝ) :
    BlockJacquetFunctional μ L₁ L₂ (c • G + G') g = c * BlockJacquetFunctional μ L₁ L₂ G g + BlockJacquetFunctional μ L₁ L₂ G' g := by
  unfold BlockJacquetFunctional
  rw [← smul_eq_mul, ← map_smul, ← map_add]
  congr 1
  funext m
  simp only [P2_lin, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem stepA (hp : ConcatenatedPartialIntegralSmooth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂)
    {F : GL (Fin (n₁ + n₂)) ℝ → ℂ} (hF : F ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) (u : Fin n₁ → Fin n₂ → ℝ) (y₁ : GL (Fin n₁) ℝ) (y₂ : GL (Fin n₂) ℝ)
    (t : Fin (n₁ + n₂) → ℝˣ) : BlockJacquetFunctional μ L₁ L₂ F (hi u * bl y₁ y₂ * dg t) =
      mp (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1).val.det ((n₂ : ℂ) / 2) *
        Wf μ 1 L₁ (ph μ L₂ F (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1)) (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1) := by
  have a3 := (hp μ hμ n₁ n₂ L₁ L₂ h₁ h₂ F hF).2.2.1
  unfold BlockJacquetFunctional Wf
  rw [show ∀ (c : ℂ) (h : GL (Fin n₁) ℝ → ℂ), c * lam μ 1 L₁ h = lam μ 1 L₁ (c • h) from fun c h => by rw [map_smul, smul_eq_mul]]
  congr 1
  funext m
  obtain ⟨u', hu'⟩ := exists_blockDiag_mul_upperBlock m (1 : GL (Fin n₂) ℝ) u
  have e : bl m (1 : GL (Fin n₂) ℝ) * (hi u * bl y₁ y₂ * dg t) =
      hi u' * (bl (m * (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1)) 1 * bl 1 (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1)) := by
    conv_lhs => rw [← ac_eta t, ← blockDiag_torusDiag_addCases]
    calc _ = (bl m (1 : GL (Fin n₂) ℝ) * hi u) * (bl y₁ y₂ * bl (dg fun i => t (Fin.castAdd n₂ i)) (dg fun k => t (Fin.natAdd n₁ k))) := by simp only [mul_assoc]
      _ = _ := by rw [hu']; simp only [blockDiag_mul₃, mul_assoc, mul_one, one_mul]
  simp only [Pi.smul_apply, smul_eq_mul, ph]
  rw [e, a3, Units.val_mul m, Matrix.det_mul, mp_mul (det_ne _) (det_ne _)]
  have hh := mp_inv (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1).val.det (n₂ : ℂ)
  linear_combination (-(P2 μ L₂ F (bl (m * (y₁ * dg (fun i => t (Fin.castAdd n₂ i)) * 1)) 1 * bl 1 (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1)) *
    mp m.val.det (-(n₂ : ℂ) / 2))) * hh

theorem bd (k1b : LieDerivativeRules) (k1d : InducedSpaceStability) (k2 : St_k2) (k3 : SmoothNormPolynomialGrowth) (rs : St_rs2) (hp : ConcatenatedPartialIntegralSmooth) (μ : Measure ℝ) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry)
    (h₁ : L₁.length = n₁) (h₂ : L₂.length = n₂) (e₁ e₂ : ℕ → ℝ) (T₁ : TorusBoundWithoutRootDecay μ n₁ L₁ e₁) (T₂ : TorusBoundWithoutRootDecay μ n₂ L₂ e₂) :
    ∃ (K : ℕ) (C : ℝ), ∀ f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂), ∀ B, PBk K f B → ∀ (y : GL (Fin (n₁ + n₂)) ℝ) (t : Fin (n₁ + n₂) → ℝˣ) (o : GL (Fin (n₁ + n₂)) ℝ),
      Uni y → IsUnitaryGL o → ‖BlockJacquetFunctional μ L₁ L₂ f (y * dg t * o)‖ ≤ C * B * pw (n₁ + n₂) (ap n₁ e₁ e₂) t := by
  obtain ⟨K₁, C₁, hT₁⟩ := T₁
  obtain ⟨K₂, C₂, hT₂⟩ := T₂
  obtain ⟨A, hs⟩ := secB (n₁ := n₁) k2 rs hp μ hμ L₁ L₂ h₁ h₂ e₂ K₂ C₂ hT₂
  obtain ⟨A₃, r₃, h3⟩ := k3 ℝ (n₁ + n₂) (L₁ ++ L₂) 0 (K₂ + K₁)
  refine ⟨K₂ + K₁, C₁ * (C₂ * (A * ((1 + FirstBlockCoefficientSum n₁ n₂) ^ K₁ * A₃))), fun f hf B hB y t o hy ho => ?_⟩
  have hF : (fun x => f (x * o)) ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂) := (k1d ℝ _ _ f f hf hf).2.2.2.2 o
  have hFB := (h3 (L₁ ++ L₂) (fun i _ => by simp) f hf).2 B o 1 le_rfl ((k2 ℝ _).2.1 o o ho ho).1 hB
  rw [one_pow, mul_one] at hFB
  obtain ⟨u, y₁, y₂, hy₁, hy₂, rfl⟩ := uni_dec y hy
  rw [LQ_mul_right, stepA hp μ hμ L₁ L₂ h₁ h₂ hF, norm_mul, mp_nrm y₁ _ 1 hy₁ unitary_one_real]
  have hPB := partial_seminorm_bound k1b k1d hp μ hμ L₁ L₂ h₁ h₂ K₁ K₂ (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1)
    (fun B => C₂ * (A * B) * pw n₂ (fun k => e₂ k + -(n₁ : ℝ) / 2) (fun k => t (Fin.natAdd n₁ k)))
    (fun G hG B hB x hx => hs G hG B hB x hx y₂ _ hy₂) hF _ hFB
  have hW := hT₁ _ ((hp μ hμ n₁ n₂ L₁ L₂ h₁ h₂ _ hF).2.2.2.1 (bl 1 (y₂ * dg (fun k => t (Fin.natAdd n₁ k)) * 1))) _ hPB y₁ (fun i => t (Fin.castAdd n₂ i)) 1 hy₁ unitary_one_real
  have e : ((n₂ : ℂ) / 2).re = (n₂ : ℝ) / 2 := by simp
  rw [e]
  have sp : pw (n₁ + n₂) (ap n₁ e₁ e₂) t = pw n₁ (fun k => e₁ k + (n₂ : ℝ) / 2) (fun i => t (Fin.castAdd n₂ i)) *
      pw n₂ (fun k => e₂ k + -(n₁ : ℝ) / 2) (fun k => t (Fin.natAdd n₁ k)) := by
    conv_lhs => rw [← ac_eta t]
    exact pw_addCases n₁ n₂ _ _ _ (fun i hi => by simp only [ap, if_pos hi]; ring)
      (fun k _ => by simp only [ap, if_neg (by omega : ¬ n₁ + k < n₁), Nat.add_sub_cancel_left]; ring) _ _
  rw [sp, ← prod_md_rpow_mul_pw]
  calc _ ≤ (∏ i, md (t (Fin.castAdd n₂ i)).val ^ ((n₂ : ℝ) / 2)) * _ :=
        mul_le_mul_of_nonneg_left hW (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (md_pos _).le _)
    _ = _ := by unfold pw; ring

end GeneralLinearForms.Proofs₂.LeviFunctionalBound
