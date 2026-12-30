import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.JacquetIntegrals.CornerInvariance

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg

variable {i l : ℕ}

lemma det_uni (g : GL (Fin i) ℝ) (h : Uni g) : g.val.det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · exact Finset.prod_eq_one fun a _ => by rw [h a a le_rfl, if_pos rfl]
  · intro a b hab
    have h1 : b < a := hab
    rw [h a b h1.le, if_neg (ne_of_gt h1)]

lemma det_uni' (g : GL (Fin i) ℝ) (h : Uni g) : g⁻¹.val.det = 1 := by
  have : g⁻¹.val.det * g.val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul]; simp
  rwa [det_uni g h, mul_one] at this

lemma modulus_one_real : md (1 : ℝ) = 1 := by simp [md]

lemma mp_one (s : ℂ) : mp (1 : ℝ) s = 1 := by simp [mp, modulus_one_real]

lemma mpT (hlin : ArchimedeanRankinSelberg.St_lin) (μ : Measure ℝ) (hμ : μ.IsAddHaarMeasure) (y₁ : GL (Fin i) ℝ) (y₂ : GL (Fin l) ℝ) (h1 : Uni y₁) (h2 : Uni y₂) (u : Fin l → Fin i → ℝ) :
    MeasurePreserving (fun v => tw y₁ y₂ v + u) (muM μ l i) (muM μ l i) := by
  obtain ⟨-, -, hL, hR⟩ := hlin ℝ μ hμ l i
  have a1 : MeasurePreserving (fun x : Fin l → Fin i → ℝ => (of.symm (of x * y₁.val) : Fin l → Fin i → ℝ)) (muM μ l i) (muM μ l i) := by
    refine ⟨?_, ?_⟩
    · refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
      show Measurable fun x : Fin l → Fin i → ℝ => (of x * y₁.val) a b
      simp only [Matrix.mul_apply, of_apply]
      fun_prop
    · rw [hR y₁, det_uni y₁ h1, modulus_one_real]; simp
  have a2 : MeasurePreserving (fun x : Fin l → Fin i → ℝ => (of.symm (y₂⁻¹.val * of x) : Fin l → Fin i → ℝ)) (muM μ l i) (muM μ l i) := by
    refine ⟨?_, ?_⟩
    · refine measurable_pi_lambda fun a => measurable_pi_lambda fun b => ?_
      show Measurable fun x : Fin l → Fin i → ℝ => (y₂⁻¹.val * of x) a b
      simp only [Matrix.mul_apply, of_apply]
      fun_prop
    · rw [hL y₂⁻¹, det_uni' y₂ h2, modulus_one_real]; simp
  have : (muM μ l i).IsAddRightInvariant := by unfold muM; infer_instance
  exact (measurePreserving_add_right (muM μ l i) u).comp (a2.comp a1)

variable (μ : Measure ℝ) {n₁ n₂ : ℕ}

lemma P2_lin (L₂ : List CharacterEntry) (a : ℂ) (f f' : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g : GL (Fin (n₁ + n₂)) ℝ) :
    P2 μ L₂ (a • f + f') g = a * P2 μ L₂ f g + P2 μ L₂ f' g := by
  unfold ArchimedeanRankinSelberg.P2
  have : (fun m₂ : GL (Fin n₂) ℝ => (a • f + f') (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2)) =
      a • (fun m₂ : GL (Fin n₂) ℝ => f (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2)) +
        fun m₂ : GL (Fin n₂) ℝ => f' (bl (1 : GL (Fin n₁) ℝ) m₂ * g) * mp m₂.val.det ((n₁ : ℂ) / 2) := by
    funext m; simp; ring
  rw [this, map_add, map_smul, smul_eq_mul]

lemma LQ_smul_add (L₁ L₂ : List CharacterEntry) (a : ℂ) (f f' : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g : GL (Fin (n₁ + n₂)) ℝ) :
    BlockJacquetFunctional μ L₁ L₂ (a • f + f') g = a * BlockJacquetFunctional μ L₁ L₂ f g + BlockJacquetFunctional μ L₁ L₂ f' g := by
  unfold BlockJacquetFunctional
  have : (fun m₁ : GL (Fin n₁) ℝ => P2 μ L₂ (a • f + f') (bl m₁ (1 : GL (Fin n₂) ℝ) * g) * mp m₁.val.det (-(n₂ : ℂ) / 2)) =
      a • (fun m₁ : GL (Fin n₁) ℝ => P2 μ L₂ f (bl m₁ (1 : GL (Fin n₂) ℝ) * g) * mp m₁.val.det (-(n₂ : ℂ) / 2)) +
        fun m₁ : GL (Fin n₁) ℝ => P2 μ L₂ f' (bl m₁ (1 : GL (Fin n₂) ℝ) * g) * mp m₁.val.det (-(n₂ : ℂ) / 2) := by
    funext m; simp [P2_lin]; ring
  rw [this, map_add, map_smul, smul_eq_mul]

lemma LQ_comp_mul_right (L₁ L₂ : List CharacterEntry) (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (g y : GL (Fin (n₁ + n₂)) ℝ) :
    BlockJacquetFunctional μ L₁ L₂ (fun x => f (x * y)) g = BlockJacquetFunctional μ L₁ L₂ f (g * y) := by
  unfold BlockJacquetFunctional ArchimedeanRankinSelberg.P2
  simp only [mul_assoc]

lemma P2_y (hlam : St_lam) (hrs : St_rs2) (hp : ConcatenatedPartialIntegralSmooth) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (l1 : L₁.length = n₁) (l2 : L₂.length = n₂)
    (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) (y₂ : GL (Fin n₂) ℝ) (h2 : Uni y₂) (g : GL (Fin (n₁ + n₂)) ℝ) :
    P2 μ L₂ f (bl (1 : GL (Fin n₁) ℝ) y₂ * g) = ek (1 * SymmetricFunctions.sup 0 y₂) * P2 μ L₂ f g := by
  rw [(hp μ hμ n₁ n₂ L₁ L₂ l1 l2 f hf).2.2.2.2 y₂ g, det_uni y₂ h2, mp_one, one_mul]
  exact (hlam ℝ μ n₂ 1 hμ one_ne_zero).typ L₂ _ (((hrs n₁ n₂ L₁ L₂ l1 l2).1 f hf).2.1 g) y₂ h2

lemma LQ_y (hlam : St_lam) (hrs : St_rs2) (hp : ConcatenatedPartialIntegralSmooth) (hμ : IsSelfDualMeasure μ) (L₁ L₂ : List CharacterEntry) (l1 : L₁.length = n₁) (l2 : L₂.length = n₂)
    (f : GL (Fin (n₁ + n₂)) ℝ → ℂ) (hf : f ∈ NormalisedPrincipalSeries (𝕜 := ℝ) (n := n₁ + n₂) (L₁ ++ L₂)) (y₁ : GL (Fin n₁) ℝ) (y₂ : GL (Fin n₂) ℝ) (h1 : Uni y₁) (h2 : Uni y₂)
    (g : GL (Fin (n₁ + n₂)) ℝ) : BlockJacquetFunctional μ L₁ L₂ f (bl y₁ y₂ * g) = ek (1 * SymmetricFunctions.sup 0 y₁) * ek (1 * SymmetricFunctions.sup 0 y₂) * BlockJacquetFunctional μ L₁ L₂ f g := by
  have t := (hlam ℝ μ n₁ 1 hμ one_ne_zero).typ L₁ _ ((hp μ hμ n₁ n₂ L₁ L₂ l1 l2 f hf).2.2.2.1 g) y₁ h1
  unfold BlockJacquetFunctional
  rw [mul_comm (ek (1 * SymmetricFunctions.sup 0 y₁)), mul_assoc, ← t, ← smul_eq_mul (a := ek (1 * SymmetricFunctions.sup 0 y₂)), ← map_smul]
  congr 1
  funext m
  have e : bl m (1 : GL (Fin n₂) ℝ) * (bl y₁ y₂ * g) = bl (1 : GL (Fin n₁) ℝ) y₂ * (bl (m * y₁) (1 : GL (Fin n₂) ℝ) * g) := by
    rw [← mul_assoc, ← mul_assoc, blockDiag_mul_blockDiag₃, blockDiag_mul_blockDiag₃]; simp
  have d : (m * y₁).val.det = m.val.det := by rw [Units.val_mul, Matrix.det_mul, det_uni y₁ h1, mul_one]
  rw [e, P2_y μ hlam hrs hp hμ L₁ L₂ l1 l2 f hf y₂ h2]
  simp only [Pi.smul_apply, smul_eq_mul, d]
  ring

end GeneralLinearForms.Proofs₂.JacquetIntegralFunctional
