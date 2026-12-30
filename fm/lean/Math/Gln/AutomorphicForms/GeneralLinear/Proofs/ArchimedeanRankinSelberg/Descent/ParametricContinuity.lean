import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.Descent
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.HaarMeasure.SchwartzIntegrability
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.DeterminantNormBound
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.RowReduction.DeterminantLemmas

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap Nat

noncomputable section
namespace GeneralLinearForms.Proofs₂.DescentIntegrandBounds
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanWhittakerIntegrals GeneralLinearForms.ArchimedeanRankinSelberg
open GeneralLinearForms.Proofs₂.HaarGroupIntegrability (P P_one md_det_le_factorial_pow_mul_P_pow pow_mul_one_add_inv_pow_mul_div_le hint core)

variable {𝕜 : Type} [RCLike 𝕜] {i l n : ℕ}

lemma one_ent {m : ℕ} (a b : Fin m) : ‖(1 : Matrix (Fin m) (Fin m) 𝕜) a b‖ ≤ 1 := by
  rw [Matrix.one_apply]; split_ifs <;> simp

lemma blk_bd (A : Matrix (Fin i) (Fin i) 𝕜) (Bm : Matrix (Fin i) (Fin l) 𝕜) (Cm : Matrix (Fin l) (Fin i) 𝕜)
    (D : Matrix (Fin l) (Fin l) 𝕜) (C : ℝ) (hA : ∀ a b, ‖A a b‖ ≤ C) (hB : ∀ a b, ‖Bm a b‖ ≤ C) (hC : ∀ a b, ‖Cm a b‖ ≤ C)
    (hD : ∀ a b, ‖D a b‖ ≤ C) (a b : Fin (i + l)) :
    ‖(reindex finSumFinEquiv finSumFinEquiv (fromBlocks A Bm Cm D)) a b‖ ≤ C := by
  rw [reindex_apply, submatrix_apply]
  rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b'
  · exact hA a' b'
  · exact hB a' b'
  · exact hC a' b'
  · exact hD a' b'

lemma entryBound_blockDiag_one_left (x : GL (Fin l) 𝕜) (C : ℝ) (hC : 1 ≤ C) (h : HasEntriesBoundedBy C x) : HasEntriesBoundedBy C (bl (1 : GL (Fin i) 𝕜) x) := by
  have h0 : ∀ (p q : ℕ) (a : Fin p) (b : Fin q), ‖(0 : Matrix (Fin p) (Fin q) 𝕜) a b‖ ≤ C := fun p q a b => by
    simp; linarith
  exact fun a b => ⟨blk_bd _ _ _ _ C (fun a b => (one_ent a b).trans hC) (h0 _ _) (h0 _ _) (fun a b => (h a b).1) a b,
    blk_bd _ _ _ _ C (fun a b => (one_ent a b).trans hC) (h0 _ _) (h0 _ _) (fun a b => (h a b).2) a b⟩

lemma bn_one_add_norm_lo (v : Fin l → Fin i → 𝕜) : HasEntriesBoundedBy (1 + ‖v‖) (lo v) := by
  have hv : 0 ≤ ‖v‖ := norm_nonneg v
  have h0 : ∀ (p q : ℕ) (a : Fin p) (b : Fin q), ‖(0 : Matrix (Fin p) (Fin q) 𝕜) a b‖ ≤ 1 + ‖v‖ := fun p q a b => by
    simp; linarith
  have h1 : ∀ (p : ℕ) (a b : Fin p), ‖(1 : Matrix (Fin p) (Fin p) 𝕜) a b‖ ≤ 1 + ‖v‖ := fun p a b =>
    (one_ent a b).trans (by linarith)
  have h2 : ∀ a b, ‖v a b‖ ≤ 1 + ‖v‖ := fun a b =>
    ((norm_le_pi_norm (v a) b).trans (norm_le_pi_norm v a)).trans (by linarith)
  exact fun a b => ⟨blk_bd _ _ _ _ _ (h1 _) (h0 _ _) h2 (h1 _) a b,
    blk_bd _ _ _ _ _ (h1 _) (h0 _ _) (fun a b => by simpa using h2 a b) (h1 _) a b⟩

lemma lo_cont : Continuous (lo : (Fin l → Fin i → 𝕜) → GL (Fin (i + l)) 𝕜) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun v : Fin l → Fin i → 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) 𝕜) 0 (of v) 1)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_id continuous_const).matrix_reindex _ _
  · show Continuous fun v : Fin l → Fin i → 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) 𝕜) 0 (-of v) 1)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const (continuous_id.neg) continuous_const).matrix_reindex _ _

lemma continuous_blockDiag_one_left₂ : Continuous (fun x : GL (Fin l) 𝕜 => bl (1 : GL (Fin i) 𝕜) x) := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun x : GL (Fin l) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) 𝕜) 0 0 x.val)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const Units.continuous_val).matrix_reindex _ _
  · show Continuous fun x : GL (Fin l) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (1 : Matrix (Fin i) (Fin i) 𝕜) 0 0 (x⁻¹).val)
    exact (Continuous.matrix_fromBlocks continuous_const continuous_const continuous_const Units.continuous_coe_inv).matrix_reindex _ _

theorem pt (Ψ : 𝓢(Mx n 𝕜, ℂ)) (W κ : GL (Fin n) 𝕜 → ℂ) (B C : ℝ) (N q : ℕ)
    (hb : ∀ x, ‖W x‖ ≤ B * (P (fun a b => x.val a b : Mx n 𝕜) ^ N * (1 + (md (dt x).val)⁻¹)) ^ q)
    (hc : ∀ x, ‖κ x‖ ≤ C * md (dt x).val ^ (n + q)) (x : Mx n 𝕜) :
    ‖ex0 (fun x => Ψ x.val * W x * κ x) x / md (of x).det ^ n‖ ≤
      |B| * |C| * (2 * (n ! : ℝ) ^ dd 𝕜) ^ q * (P x ^ ((N + n * dd 𝕜) * q) * ‖Ψ x‖) := by
  have hK : (1 : ℝ) ≤ (n ! : ℝ) ^ dd 𝕜 := one_le_pow₀ (by exact_mod_cast Nat.succ_le_of_lt n.factorial_pos)
  have hp := P_one x
  by_cases h : IsUnit (of x)
  · have hdet : (of x).det ≠ 0 := ((Matrix.isUnit_iff_isUnit_det _).1 h).ne_zero
    have hm : 0 < md (of x).det := by unfold md; exact pow_pos (norm_pos_iff.2 hdet) _
    have hb' := hb h.unit
    have hc' := hc h.unit
    have e1 : (dt h.unit).val = (of x).det := rfl
    have e2 : (fun a b => h.unit.val a b : Mx n 𝕜) = x := rfl
    rw [e1] at hb' hc'
    rw [e2] at hb'
    have key := pow_mul_one_add_inv_pow_mul_div_le hm hp hK (n * dd 𝕜) N q n (md_det_le_factorial_pow_mul_P_pow x)
    set m := md (of x).det
    set T := (P x ^ N * (1 + m⁻¹)) ^ q
    have hT : 0 ≤ T := by positivity
    have hW' : ‖W h.unit‖ ≤ |B| * T := hb'.trans (mul_le_mul_of_nonneg_right (le_abs_self B) hT)
    have hκ' : ‖κ h.unit‖ ≤ |C| * m ^ (n + q) := hc'.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))
    unfold ex0
    rw [dif_pos h, norm_div, norm_mul, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hm.le]
    have e3 : Ψ h.unit.val = Ψ x := rfl
    rw [e3]
    calc ‖Ψ x‖ * ‖W h.unit‖ * ‖κ h.unit‖ / m ^ n ≤ ‖Ψ x‖ * (|B| * T) * (|C| * m ^ (n + q)) / m ^ n := by gcongr
      _ = |B| * |C| * ‖Ψ x‖ * (T * m ^ (n + q) / m ^ n) := by ring
      _ ≤ |B| * |C| * ‖Ψ x‖ * ((2 * (n ! : ℝ) ^ dd 𝕜) ^ q * P x ^ ((N + n * dd 𝕜) * q)) := by gcongr
      _ = _ := by ring
  · unfold ex0
    rw [dif_neg h]
    simp only [zero_div, norm_zero]
    positivity

variable [MeasurableSpace 𝕜] [BorelSpace 𝕜]

theorem par {Z : Type} [TopologicalSpace Z] [FirstCountableTopology Z] (μ : Measure 𝕜) [μ.IsAddHaarMeasure] (Ψ : 𝓢(Mx n 𝕜, ℂ))
    (W κ : Z → GL (Fin n) 𝕜 → ℂ) (hW : ∀ z, Continuous (W z)) (hκ : ∀ z, Continuous (κ z))
    (hWz : ∀ x, Continuous fun z => W z x) (hκz : ∀ x, Continuous fun z => κ z x) (N q : ℕ)
    (hb : ∀ z₀, ∃ B C : ℝ, ∀ᶠ z in 𝓝 z₀,
      (∀ x, ‖W z x‖ ≤ B * (P (fun a b => x.val a b : Mx n 𝕜) ^ N * (1 + (md (dt x).val)⁻¹)) ^ q) ∧
      ∀ x, ‖κ z x‖ ≤ C * md (dt x).val ^ (n + q)) :
    Continuous fun z => GeneralLinearIntegral μ fun x => Ψ x.val * W z x * κ z x := by
  refine continuous_iff_continuousAt.2 fun z₀ => ?_
  obtain ⟨B, C, h⟩ := hb z₀
  unfold GeneralLinearIntegral
  refine continuousAt_of_dominated (bound := fun x => |B| * |C| * (2 * (n ! : ℝ) ^ dd 𝕜) ^ q * (P x ^ ((N + n * dd 𝕜) * q) * ‖Ψ x‖))
    (h.mono fun z hz => (core μ Ψ (W z) (κ z) (hW z) (hκ z) B C N q hz.1 hz.2).1)
    (h.mono fun z hz => ae_of_all _ fun x => pt Ψ (W z) (κ z) B C N q hz.1 hz.2 x)
    ((hint μ Ψ _).const_mul _) (ae_of_all _ fun x => ?_)
  refine ContinuousAt.div_const ?_ _
  unfold ex0
  by_cases hx : IsUnit (of x)
  · simp only [dif_pos hx]
    exact ((continuous_const.mul (hWz _)).mul (hκz _)).continuousAt
  · simp only [dif_neg hx]
    exact continuousAt_const

end GeneralLinearForms.Proofs₂.DescentIntegrandBounds
