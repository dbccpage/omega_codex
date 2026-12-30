import Gln.AutomorphicForms.GeneralLinear.NumberFields.LFunctions.RankinSelbergPairs.CellIntegral

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Pairs
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.Local GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.GodementJacquetLocalFactors GeneralLinearForms.WhittakerRays
open GeneralLinearForms.GodementJacquet (Mx ex0 muM)
open GeneralLinearForms.SpinorDefinitions (kv)
open GeneralLinearForms.LocalZetaFunction (PrincipalCongruenceSubgroup₉)
open GeneralLinearForms.GammaMultiplicativity (IsCongruenceRightInvariant SmN)
namespace Series

variable {K : Type} [Field K] [NumberField K] {v : Pl K} {n m : ℕ} (L : Place v) {W : GLv v n → ℂ} {t : kv v}

theorem continuous_transposeInverse : Continuous (transposeInverse₃ : GLv v n → GLv v n) := Units.continuous_iff.2 ⟨Units.continuous_coe_inv.matrix_transpose, Units.continuous_val.matrix_transpose⟩

variable {L}
theorem tempered_act (h : L.Tempered W) (ν : GLv v n →₀ ℂ) : L.Tempered (act ν W) := by
  intro σ hσ Ω hΩ
  choose C H using fun y : GLv v n => h σ hσ _ (hΩ.image (continuous_mul_const y))
  refine ⟨∑ y ∈ ν.support, ‖ν y‖ * C y, fun l o ho => (norm_sum_le _ _).trans ?_⟩
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [norm_mul, mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left (H y l _ ⟨o, ho, rfl⟩) (norm_nonneg _)

theorem tempered_sharp (le : m ≤ n) (h : L.Tempered W) : L.Tempered (sharp m W) := by
  intro σ hσ Ω hΩ
  obtain ⟨C, H⟩ := h σ hσ _ (hΩ.image (f := fun o => weylUnit _ n.zero_le * transposeInverse₃ o * weylUnit _ le) ((continuous_transposeInverse.const_mul _).mul_const _))
  refine ⟨C, fun l o ho => ?_⟩
  convert H (fun i => -l i.rev) _ ⟨o, ho, rfl⟩ using 3
  · rw [sharp_eq le, transposeInv_mul, transposeInv_diag, ← mul_assoc, weylUnit_mul_diag]
    simp only [mul_assoc, Pi.inv_apply, _root_.zpow_neg]
  · congr 2
    · rw [← Equiv.sum_comp Fin.revPerm]; simp
    · congr 1
      rw [twoRhoPairing, twoRhoPairing, ← Equiv.sum_comp Fin.revPerm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have : ((n - (i + 1) : ℕ) : ℤ) = n - (i + 1) := by omega
      simp [this]; ring

theorem tempered_up (le : m ≤ n) (h : L.Tempered W) {σ : ℝ} (hσ : 0 < σ) : ∃ C, ∀ l : Fin m → ℤ, ∀ o ∈ KO v m,
    ‖W (up le (dg (fun i => L.ϖ ^ l i) * o))‖ ≤ C * q v ^ (σ * ∑ i, |(l i : ℝ)| - twoRhoPairing l / 2 - (n - m) / 2 * ∑ i, (l i : ℝ)) := by
  obtain ⟨C, H⟩ := h σ hσ _ isCompact_integralGL₇
  refine ⟨C, fun l o ho => ?_⟩
  rw [map_mul, Proofs₂.RankinSelbergPairLocalFactors.upperBlock_diagonalGL_zpow]
  convert H _ _ (up_mem_KO le ho) using 3
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [Proofs₂.PairCauchyLocalFactor.twoRho_padInt, Fin.sum_univ_add]
  simp [RankinSelbergIntegrals.padWithZeros]; ring

end Series
end GeneralLinearForms.Pairs
