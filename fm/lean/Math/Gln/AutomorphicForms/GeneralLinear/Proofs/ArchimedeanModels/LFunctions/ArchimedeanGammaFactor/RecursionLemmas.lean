import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanModels.RealGroups.CapelliEigenvalues.KernelExchange
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.EntireQuotient
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanParameters.GodementJacquet.Coefficients

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.GammaFactorRecursion
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanModels

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem realDegree_pos₅ : 0 < dd 𝕜 := by unfold dd; exact Module.finrank_pos

theorem character_eq_mul_conj (t : 𝕜ˣ) : ch (0, 2 / (dd 𝕜 : ℂ)) t = cc t.val * conj (cc t.val) := by
  have hd : (dd 𝕜 : ℂ) ≠ 0 := Nat.cast_ne_zero.2 realDegree_pos₅.ne'
  have ht : 0 < ‖t.val‖ := norm_pos_iff.2 t.ne_zero
  unfold ArchimedeanWhittaker.ch md
  rw [zpow_zero, one_mul, Real.log_pow]
  have e1 : (2 / (dd 𝕜 : ℂ)) * ((dd 𝕜 * Real.log ‖t.val‖ : ℝ) : ℂ) = ((2 : ℕ) : ℂ) * (Real.log ‖t.val‖ : ℂ) := by
    push_cast; field_simp
  rw [e1, Complex.exp_nat_mul, ← Complex.ofReal_exp, Real.exp_log ht, Complex.mul_conj, ← Complex.ofReal_pow, RCLike.norm_sq_eq_def]
  unfold cc
  congr 1
  simp [Complex.normSq_apply]

theorem prod_diff (l : Multiset ℂ) (f : ℂ → ℂ) (hf : Differentiable ℂ f) : Differentiable ℂ fun s => (l.map (f s + ·)).prod := by
  induction l using Multiset.induction_on with
  | empty => simp
  | cons a l ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact (hf.add_const a).mul ih

theorem cpt_of {β β' : Mx n 𝕜 → ℂ} (h : Cpt β) (hc : Continuous β') (hs : tsupport β' ⊆ tsupport β) : Cpt β' :=
  ⟨hc, h.2.1.of_isClosed_subset (isClosed_tsupport _) hs, hs.trans h.2.2⟩

theorem pw (n : ℕ) (a : ℂ) : (-a) ^ n * (-a) ^ n = a ^ (2 * n) := by
  rw [← mul_pow, neg_mul_neg, ← pow_two, ← pow_mul]

end GeneralLinearForms.Proofs₂.GammaFactorRecursion
