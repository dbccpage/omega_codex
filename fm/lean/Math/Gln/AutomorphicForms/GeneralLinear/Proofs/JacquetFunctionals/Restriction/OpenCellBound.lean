import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.Restriction.PolynomialBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.JacquetIntegral.Bound

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetRestrictionBound
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem mp_c {t : 𝕜} {c : ℝ} (c1 : 1 ≤ c) (t0 : t ≠ 0) (h1 : ‖t‖ ≤ c) (h2 : ‖t‖⁻¹ ≤ c) : ‖mp t (1 / 2)‖ ≤ c ^ dd 𝕜 := by
  refine (CellWordDerivatives.mp_bd t0 h1 h2 _).trans ?_
  have l0 : 0 ≤ Real.log c := Real.log_nonneg c1
  have e : c ^ dd 𝕜 = Real.exp ((dd 𝕜 : ℝ) * Real.log c) := by rw [Real.exp_nat_mul, Real.exp_log (by linarith)]
  rw [e]
  apply Real.exp_le_exp.2
  have : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by simp
  rw [this]
  have : 0 ≤ (dd 𝕜 : ℝ) * Real.log c := by positivity
  linarith

theorem main : St_k1 → LieDerivativeRules → InducedSpaceStability → St_k2 → SmoothNormPolynomialGrowth → RestrictionSmoothNormBound → St_res → RestrictionDecayBound := by
  intro _ _ k1d k2 k3 res0 rs 𝕜 _ n L R N
  obtain ⟨A, r₃, h3⟩ := k3 𝕜 n L R N
  obtain ⟨C0, hC0⟩ := res0 𝕜 n N
  refine ⟨|A| * |C0| * (n.factorial : ℝ) ^ dd 𝕜 * 2 ^ (n * dd 𝕜 + r₃), ((n * dd 𝕜 + r₃ : ℕ) : ℝ), fun M hM f hf B hB x => ?_⟩
  obtain ⟨o, ho, h0, hx⟩ := pt k2 x
  set q := chh o with hq
  have hqB : HasEntriesBoundedBy (1 + ‖x‖) q := CellWordDerivatives.Bn_one_add_chh_of_norm_cx_le h0 ((k2 𝕜 (n + 1)).2.1 o o ho ho).1 (fun j => by rw [hx]; exact norm_le_pi_norm x j)
  have hqB' : HasEntriesBoundedBy (1 + ‖x‖) q⁻¹ := fun a b => ⟨(hqB a b).2, (hqB a b).1⟩
  let G₀ : GL (Fin n) 𝕜 → ℂ := fun h => f (up (Nat.le_succ n) h * o) * mp h.val.det (-1 / 2)
  have hG : G₀ ∈ NormalisedPrincipalSeries M := by
    have := (rs 𝕜 n M 0).1 _ (UniquenessOpenCellFormula.translate_right_mem_inducedSpace k1d hf ((sg (n + 1))⁻¹ * o))
    convert this using 1
    funext h
    simp only [G₀, JacquetFunctionals.res, UniquenessOpenCellFormula.unipotentRow_zero₂, mul_one]
    congr 2
    group
  have a1 := (h3 M hM G₀ hG).2 _ q⁻¹ (1 + ‖x‖) (by linarith [norm_nonneg x]) hqB' (hC0 f hf.1 B hB o ho)
  set κ := ch (M.getD n 0) (Units.mk0 _ h0) * mp (o.val (Fin.last n) 0) (-(n : ℂ) / 2) with hκ
  have κ0 : κ ≠ 0 := by
    intro h
    have h1 : ‖κ‖ = 0 := by rw [h, norm_zero]
    rw [hκ, norm_mul, norm_character_eq_exp_log_modulus, mp_norm, ← Real.exp_add] at h1
    exact (Real.exp_pos _).ne' h1
  have dq : (q⁻¹).val.det * q.val.det = 1 := by rw [← Matrix.det_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.det_one]
  have dq0 : (q⁻¹).val.det ≠ 0 := left_ne_zero_of_mul_eq_one dq
  have e : JacquetFunctionals.res f x = (κ⁻¹ * mp (q⁻¹).val.det (1 / 2)) • fun h => G₀ (h * q⁻¹) := by
    funext h
    simp only [Pi.smul_apply, smul_eq_mul, G₀, JacquetFunctionals.res]
    rw [key hf o h0 h, hx, ← hκ, Units.val_mul, Matrix.det_mul, (JacquetCharacterSmoothness.main 𝕜 0 (-1 / 2)).2.2.1 _ _ (CellBlockCoordinates.det_val_ne_zero₂ h) dq0]
    have m := UniquenessOpenCellFormula.mp_half (q⁻¹).val.det
    have k1 : κ⁻¹ * κ = 1 := inv_mul_cancel₀ κ0
    linear_combination (-(f (up (Nat.le_succ n) h * sg (n + 1) * ur x) * mp h.val.det (-1 / 2))) * m - (f (up (Nat.le_succ n) h * sg (n + 1) * ur x) * mp h.val.det (-1 / 2) * mp (q⁻¹).val.det (-1 / 2) * mp (q⁻¹).val.det (1 / 2)) * k1
  rw [e]
  refine UniquenessOpenCellFormula.derivBound_mono_bound (UniquenessOpenCellFormula.derivBound_smul a1 _) ?_
  rw [norm_mul]
  have c1 : (1 : ℝ) ≤ n.factorial * (1 + ‖x‖) ^ n := by
    have h1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (Nat.factorial_ne_zero n)
    have h2 : (1 : ℝ) ≤ (1 + ‖x‖) ^ n := one_le_pow₀ (by linarith [norm_nonneg x])
    nlinarith
  have hv := norm_sq_mul_normWeight_eq_one_of_unitary ho h0
  rw [hx] at hv
  refine fin A C0 B _ (nx x) ‖x‖ _ _ n.factorial r₃ n (dd 𝕜) (UniquenessOpenCellFormula.one_le_normWeight₂ x) (norm_nonneg x) (UniquenessOpenCellFormula.norm_le_normWeight x) (JacquetIntegralBound₂.nonneg_of_PBk hB) (norm_nonneg _)
    (kap_inv (M.getD n 0) h0 (UniquenessOpenCellFormula.one_le_normWeight₂ x) hv n) (norm_nonneg _) (by positivity) (mp_c c1 dq0 (CellWordDerivatives.det_bd fun a b => (hqB' a b).1) ?_)
  have : ‖(q⁻¹).val.det‖⁻¹ = ‖q.val.det‖ := by
    rw [← norm_inv, eq_comm]; congr 1; exact eq_inv_of_mul_eq_one_right dq
  rw [this]
  exact CellWordDerivatives.det_bd fun a b => (hqB a b).1

end GeneralLinearForms.Proofs₂.JacquetRestrictionBound
