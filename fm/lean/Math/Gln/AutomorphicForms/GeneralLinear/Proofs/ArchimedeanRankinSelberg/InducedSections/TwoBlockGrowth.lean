import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanRankinSelberg.InducedSections.Growth

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.TwoBlockSectionGrowth
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

open GeneralLinearForms.Proofs₂.MatrixEntryBounds₂ GeneralLinearForms.Proofs₂.PrincipalSeriesGrowth

variable {𝕜 : Type} [RCLike 𝕜] {i l : ℕ}

theorem continuous_blockDiag₂ : Continuous fun p : GL (Fin i) 𝕜 × GL (Fin l) 𝕜 => bl p.1 p.2 := by
  rw [Units.continuous_iff]
  constructor
  · show Continuous fun p : GL (Fin i) 𝕜 × GL (Fin l) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks p.1.val 0 0 p.2.val)
    exact ((Units.continuous_val.comp continuous_fst).matrix_fromBlocks continuous_const continuous_const (Units.continuous_val.comp continuous_snd)).matrix_reindex _ _
  · show Continuous fun p : GL (Fin i) 𝕜 × GL (Fin l) 𝕜 => reindex finSumFinEquiv finSumFinEquiv (fromBlocks (p.1⁻¹).val 0 0 (p.2⁻¹).val)
    exact ((Units.continuous_val.comp (continuous_inv.comp continuous_fst)).matrix_fromBlocks continuous_const continuous_const (Units.continuous_val.comp (continuous_inv.comp continuous_snd))).matrix_reindex _ _

theorem entryBound_blockDiag (m₁ : GL (Fin i) 𝕜) (m₂ : GL (Fin l) 𝕜) (C : ℝ) (hC : 0 ≤ C) (h1 : HasEntriesBoundedBy C m₁) (h2 : HasEntriesBoundedBy C m₂) : HasEntriesBoundedBy C (bl m₁ m₂) := by
  intro a b
  constructor
  · show ‖(reindex finSumFinEquiv finSumFinEquiv (fromBlocks m₁.val 0 0 m₂.val)) a b‖ ≤ C
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b' <;> simp [hC, (h1 _ _).1, (h2 _ _).1]
  · show ‖(reindex finSumFinEquiv finSumFinEquiv (fromBlocks m₁.inv 0 0 m₂.inv)) a b‖ ≤ C
    rw [Matrix.reindex_apply, Matrix.submatrix_apply]
    rcases finSumFinEquiv.symm a with a' | a' <;> rcases finSumFinEquiv.symm b with b' | b' <;> simp only [fromBlocks_apply₁₁, fromBlocks_apply₁₂, fromBlocks_apply₂₁, fromBlocks_apply₂₂, Matrix.zero_apply, norm_zero, hC, (h1 _ _).2, (h2 _ _).2]

theorem cmp {n : ℕ} (s : ℂ) : Continuous fun m : GL (Fin n) 𝕜 => mp m.val.det s := by
  unfold mp
  have h1 : Continuous fun m : GL (Fin n) 𝕜 => md m.val.det := by
    unfold md; exact (Units.continuous_val.matrix_det.norm).pow _
  have h2 : Continuous fun m : GL (Fin n) 𝕜 => Real.log (md m.val.det) := h1.log fun m => (modulus_unit_pos (dt m)).ne'
  exact (continuous_const.mul (Complex.continuous_ofReal.comp h2)).cexp

theorem norm_modulusPow_det_le_of_entryBound {n : ℕ} (s : ℂ) (m : GL (Fin n) 𝕜) (C : ℝ) (hC : 1 ≤ C) (h : HasEntriesBoundedBy C m) :
    ‖mp m.val.det s‖ ≤ ((n.factorial : ℝ) ^ dd 𝕜) ^ ⌈|s.re|⌉₊ * C ^ (n * (dd 𝕜 * ⌈|s.re|⌉₊)) := by
  have e : ‖mp m.val.det s‖ = md (dt m).val ^ s.re := norm_modulusPow_unit (dt m) s
  rw [e]
  have hf1 : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.succ_le_of_lt (Nat.factorial_pos n)
  have hCn : (1 : ℝ) ≤ C ^ n := one_le_pow₀ hC
  have b1 : md (dt m).val ≤ (n.factorial * C ^ n) ^ dd 𝕜 := by
    unfold md; exact pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_factorial_mul_pow m.val C fun a b => (h a b).1) _
  have b2 : (md (dt m).val)⁻¹ ≤ (n.factorial * C ^ n) ^ dd 𝕜 := by
    rw [← modulus_unit_inv, ← dinv]; unfold md
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_det_le_factorial_mul_pow (m⁻¹).val C fun a b => (h a b).2) _
  have h3 := rpow_le_pow_natCeil_abs _ _ s.re (modulus_unit_pos (dt m)) (one_le_pow₀ (by nlinarith)) b1 b2
  have h4 : ((n.factorial * C ^ n : ℝ) ^ dd 𝕜) ^ ⌈|s.re|⌉₊ = ((n.factorial : ℝ) ^ dd 𝕜) ^ ⌈|s.re|⌉₊ * C ^ (n * (dd 𝕜 * ⌈|s.re|⌉₊)) := by
    rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul C, ← pow_mul C, mul_assoc]
  rwa [h4] at h3

theorem main : ArchimedeanWhittakerIntegrals.ModulusCharacterKernelRules → DiagonalBlockModerateGrowth := by
  intro _ 𝕜 _ i l φ s₁ s₂ g hLG
  obtain ⟨r, hr⟩ := hLG
  obtain ⟨hc, B, hB⟩ := hr 1
  simp only [one_mul, MonoidHom.id_apply] at hc hB
  refine ⟨?_, ?_⟩
  · exact ((hc.comp (continuous_blockDiag₂.mul continuous_const)).mul ((cmp s₁).comp continuous_fst)).mul ((cmp s₂).comp continuous_snd)
  · obtain ⟨D, hD1, hD⟩ := exists_entryBound g
    have hn0 : (0 : ℝ) ≤ ((i + l : ℕ) : ℝ) := Nat.cast_nonneg _
    set q : ℝ := (((i + l : ℕ) : ℝ) + 1) * D with hq
    have hq1 : 1 ≤ q := by rw [hq]; nlinarith
    have hB0 : 0 ≤ B := by
      have := hB 1 1 le_rfl (by
        intro a b
        constructor
        · simp only [Units.val_one, Matrix.one_apply]; split_ifs <;> simp
        · simp only [Units.inv_eq_val_inv, inv_one, Units.val_one, Matrix.one_apply]; split_ifs <;> simp)
      simp only [one_pow, mul_one] at this
      exact le_trans (norm_nonneg _) this
    refine ⟨r + i * (dd 𝕜 * ⌈|s₁.re|⌉₊) + l * (dd 𝕜 * ⌈|s₂.re|⌉₊), B * q ^ r * ((i.factorial : ℝ) ^ dd 𝕜) ^ ⌈|s₁.re|⌉₊ * ((l.factorial : ℝ) ^ dd 𝕜) ^ ⌈|s₂.re|⌉₊, fun m₁ m₂ C hC h1 h2 => ?_⟩
    have hC0 : 0 ≤ C := by linarith
    have hb := entryBound_mul (bl m₁ m₂) g C D hC0 (entryBound_blockDiag m₁ m₂ C hC0 h1 h2) hD
    have e1 := hB _ (q * C) (by nlinarith) hb
    have e2 := norm_modulusPow_det_le_of_entryBound s₁ m₁ C hC h1
    have e3 := norm_modulusPow_det_le_of_entryBound s₂ m₂ C hC h2
    rw [norm_mul, norm_mul]
    calc _ ≤ (B * (q * C) ^ r) * (((i.factorial : ℝ) ^ dd 𝕜) ^ ⌈|s₁.re|⌉₊ * C ^ (i * (dd 𝕜 * ⌈|s₁.re|⌉₊))) * (((l.factorial : ℝ) ^ dd 𝕜) ^ ⌈|s₂.re|⌉₊ * C ^ (l * (dd 𝕜 * ⌈|s₂.re|⌉₊))) := by
          gcongr
      _ = _ := by rw [mul_pow, pow_add, pow_add]; ring

end GeneralLinearForms.Proofs₂.TwoBlockSectionGrowth
