import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanConverse.Kernels.GaugeScaling

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory SchwartzMap
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.KernelGaugeIntegral
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanParameters GeneralLinearForms.ArchimedeanConverse
open GeneralLinearForms.Proofs₂.L_j35
open GeneralLinearForms.Proofs₂.DominatedFamilyIntegral (kd_comp_mul_left swap measurable_toUnit extendZero_eq_ite)
open GeneralLinearForms.Proofs₂.KernelRapidDecay (bn_mul_le_mul_bn bn_le_of_Bn)
open GeneralLinearForms.Proofs₂.WhittakerCutoffContinuation (groupNorm_ge_one groupNorm_continuous)

variable {n : ℕ}

theorem gg_integral_of_dominated (hgi : ArchimedeanWhittakerIntegrals.St_gi) (hkl : ArchimedeanWhittakerIntegrals.St_kl) {X : Type} [MeasurableSpace X] (ν : Measure X) [SFinite ν] (L : List CharacterEntry)
    (F : X → GL (Fin n) ℝ → ℂ) (V : X → ℝ) (r : ℕ) (hF : ∀ x, GG volume (MonoidHom.id _) L (F x) ∧ Continuous (F x))
    (hm : ∀ g, Measurable fun x => F x g) (hb : ∀ x g, ‖F x g‖ ≤ V x * bn g ^ r) (hV : Integrable V ν) :
    GG volume (MonoidHom.id _) L fun g => ∫ x, F x g ∂ν := by
  have hV0 : ∀ x, 0 ≤ V x := fun x => nnOf (hb x)
  have hLG0 : LG (MonoidHom.id _) (fun g : GL (Fin n) ℝ => ((bn g ^ r : ℝ) : ℂ)) :=
    growth_of_polynomial_bound (D := 1) (r := r) (continuous_ofReal.comp (groupNorm_continuous.pow r)) fun g => by
      rw [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (bpos g).le r), one_mul]
  refine ⟨lg_integral_of_dominated ν F V r (fun x => (hF x).2) hm hb hV, fun i k₀ hk₀ a Ψ g => ?_⟩
  obtain ⟨c₀, _, hK⟩ := hkl ℝ volume inferInstance
  obtain ⟨hKL, hKR, -⟩ := hK i k₀ hk₀ L
  obtain ⟨Ψ', hΨ'⟩ := GeneralLinearForms.Proofs₂.LocalZetaEquation.fmS (n := n) (volume : Measure ℝ) Ψ
  have cval : Continuous fun x : GL (Fin n) ℝ => (x.val : Mx n ℝ) := Units.continuous_val
  have cdt : Continuous fun x : GL (Fin n) ℝ => dt x := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.continuous_detUnit₄
  have cmd : ∀ ρ : ℝ, Continuous fun x : GL (Fin n) ℝ => ((md (dt x).val ^ ρ : ℝ) : ℂ) := fun ρ => by
    refine continuous_ofReal.comp (Continuous.rpow_const ?_ fun x => Or.inl ?_)
    · unfold md; exact (continuous_norm.comp (Units.continuous_val.comp cdt)).pow _
    · unfold md; exact (pow_pos (norm_pos_iff.2 (dt x).ne_zero) _).ne'
  have cj : ∀ x, Continuous fun y : GL (Fin n) ℝ => F x (g * (MonoidHom.id _) y) := fun x =>
    (hF x).2.comp (continuous_const.mul continuous_id)
  obtain ⟨-, -, -, -, h1⟩ := hgi ℝ volume inferInstance n (GL (Fin n) ℝ) (MonoidHom.id _) _ hLG0 (((n : ℝ) - 1) / 2) Ψ g
  obtain ⟨-, -, -, -, h2⟩ := hgi ℝ volume inferInstance n (GL (Fin n) ℝ) (MonoidHom.id _) _ hLG0 (((n : ℝ) + 1) / 2) Ψ' g
  have s1 := swap ν (fun x y => F x (g * (MonoidHom.id _) y)) V (fun y => bn (g * (MonoidHom.id _) y) ^ r)
    (fun y => Ψ y.val * leftListKernel volume i k₀ L (a * dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ))
    (((Ψ.continuous.comp cval).mul (hKL.1.comp (continuous_const.mul cdt))).mul (cmd _)) cj (fun y => hm _) hV0 (fun x y => hb x _) hV
    (by convert (h1 _ (kd_comp_mul_left hKL a)).1 using 2; ring)
  have s2 := swap ν (fun x y => F x (g * (MonoidHom.id _) y⁻¹)) V (fun y => bn (g * (MonoidHom.id _) y⁻¹) ^ r)
    (fun y => Ψ' y.val * rightListKernel volume i k₀ L (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ))
    (((Ψ'.continuous.comp cval).mul (hKR.1.comp (continuous_const.div' cdt))).mul (cmd _)) (fun x => (cj x).comp continuous_inv)
    (fun y => hm _) hV0 (fun x y => hb x _) hV
    (by convert (h2 _ (kd_comp_mul_left hKR a)).2 using 2; rw [div_eq_mul_inv]; ring)
  have l1 : ∀ w : GL (Fin n) ℝ → ℂ, GeneralLinearIntegral volume (fun x => Ψ x.val * w (g * (MonoidHom.id _) x) * leftListKernel volume i k₀ L (a * dt x) * (md (dt x).val ^ (((n : ℝ) - 1) / 2) : ℝ)) =
      GeneralLinearIntegral volume (fun y => Ψ y.val * leftListKernel volume i k₀ L (a * dt y) * ((md (dt y).val ^ (((n : ℝ) - 1) / 2) : ℝ) : ℂ) * w (g * (MonoidHom.id _) y)) := fun w => by
    congr 1; funext x; ring
  have l2 : ∀ w : GL (Fin n) ℝ → ℂ, GeneralLinearIntegral volume (fun y => MatrixFourierTransform₂ volume Ψ y.val * w (g * (MonoidHom.id _) y⁻¹) * rightListKernel volume i k₀ L (a / dt y) * (md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ)) =
      GeneralLinearIntegral volume (fun y => Ψ' y.val * rightListKernel volume i k₀ L (a / dt y) * ((md (dt y).val ^ (((n : ℝ) + 1) / 2) : ℝ) : ℂ) * w (g * (MonoidHom.id _) y⁻¹)) := fun w => by
    congr 1; funext x; rw [show MatrixFourierTransform₂ volume Ψ x.val = Ψ' x.val from (hΨ' _).symm]; ring
  have fin := integral_congr_ae (μ := ν) (ae_of_all _ fun x => ((l1 (F x)).symm.trans ((hF x).1.2 i k₀ hk₀ a Ψ g)).trans (l2 (F x)))
  exact (l1 fun g => ∫ x, F x g ∂ν).trans (s1.trans (fin.trans (s2.symm.trans (l2 fun g => ∫ x, F x g ∂ν).symm)))

theorem main : ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.St_gi → ArchimedeanRankinSelberg.WeakEquationPermTranslateInvariance → GodementJacquetEquationOfConvolution := by
  intro hkl hgi hP n r κ W C L hκ hI hW hb hG
  have := GeneralLinearForms.Proofs₂.HaarGroupIntegrability.haar (𝕜 := ℝ) (n := n) volume
  have hC : 0 ≤ C := nnOf hb
  have hD : Measurable fun y : Mx n ℝ => ((md (of y).det : ℝ) : ℂ) ^ n := by
    have : Continuous fun y : Mx n ℝ => ((md (of y).det : ℝ) : ℂ) ^ n := by
      unfold md
      exact (continuous_ofReal.comp ((continuous_norm.comp
        (continuous_id.matrix_det : Continuous fun y : Matrix (Fin n) (Fin n) ℝ => y.det)).pow _)).pow n
    exact this.measurable
  let cx : Mx n ℝ → ℂ := fun x => if IsUnit (of x) then κ (uf x) / ((md (of x).det : ℝ) : ℂ) ^ n else 0
  have hcx : Measurable cx := Measurable.ite unit_open.measurableSet ((hκ.comp measurable_toUnit).div hD) measurable_const
  have e : cvR W κ = fun g => ∫ x, W (g * uf x) * cx x ∂muM volume n n := by
    funext g
    unfold cvR GeneralLinearIntegral
    congr 1; funext x
    rw [extendZero_eq_ite]
    by_cases h : IsUnit (of x)
    · simp only [cx, if_pos h]; push_cast; ring
    · simp only [cx, if_neg h]; simp
  rw [e]
  refine gg_integral_of_dominated hgi hkl (muM volume n n) L (fun x g => W (g * uf x) * cx x) (fun x => C * (‖cx x‖ * bn (uf x) ^ r)) r
    (fun x => ⟨gaugeClass_mul_const ((hP ℝ volume GeneralLinearForms.Proofs₂.SelfDualMeasureReal.sdR n _ (MonoidHom.id _) L W hG).2.1 (uf x)) (cx x),
      (hW.comp (continuous_id.mul continuous_const)).mul continuous_const⟩)
    (fun g => ((hW.comp (continuous_const.mul continuous_id)).measurable.comp measurable_toUnit).mul hcx) (fun x g => ?_) ?_
  · rw [norm_mul]
    calc ‖W (g * uf x)‖ * ‖cx x‖ ≤ C * (bn g * bn (uf x)) ^ r * ‖cx x‖ :=
          mul_le_mul_of_nonneg_right ((hb _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (bpos _).le (bn_mul_le_mul_bn _ _) r) hC)) (norm_nonneg _)
      _ = _ := by rw [mul_pow]; ring
  · refine Integrable.const_mul ?_ C
    refine hI.norm.congr (ae_of_all _ fun x => ?_)
    simp only [extendZero_eq_ite]
    by_cases h : IsUnit (of x)
    · simp only [cx, if_pos h, norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (bpos (uf x)).le r)]
      push_cast; ring
    · simp [cx, h]

end GeneralLinearForms.Proofs₂.KernelGaugeIntegral
