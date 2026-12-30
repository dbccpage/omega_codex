import Gln.AutomorphicForms.GeneralLinear.Proofs.LocalZetaFunction.MultiplicityOne.LastRowCongruence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.LocalZetaFunction GeneralLinearForms.ForcedZeros

variable {k : Type} [Field k] [NumberField k] {n : ℕ} {v : Pl k}

theorem rl (C : AdelicGLComponentProperties k n) (hm : St_mat) (Mv : (Ad k)ˣ) (Q : GL (Fin n) (v.adicCompletion k) → Prop) (q1 : Q 1)
    (qN : ∀ y x, Uni y → (Q (y * x) ↔ Q x)) (qK : ∀ x m, InPrincipalCongruenceSubgroup₂ v Mv m → (Q (x * m) ↔ Q x))
    (qS : ∀ x, Q x → ∃ b κ, Uni b ∧ κ ∈ KO v n ∧ x = b * κ)
    {J : Type} [Fintype J] (κ : J → GL (Fin n) (v.adicCompletion k)) (hR : IsPermutedCompactFamily v Mv κ) (ϖ : (v.adicCompletion k)ˣ) (hϖ : Unif v ϖ) (hϖ1 : ‖ϖ.val‖ < 1) :
    LocalMeanTorusSeriesCondition v 0 (fun x => if Q x then (1 : ℂ) else 0) (fun _ => 1) := by
  obtain ⟨hJ, hκ, hσ⟩ := hR
  set C₀ : GL (Fin n) (v.adicCompletion k) → ℂ := fun x => if Q x then (1 : ℂ) else 0 with hC₀
  have cK : ∀ x m, InPrincipalCongruenceSubgroup₂ v Mv m → C₀ (x * m) = C₀ x := fun x m h => by simp only [hC₀, qK x m h]
  have cN : ∀ y x, Uni y → C₀ (y * x) = C₀ x := fun y x h => by simp only [hC₀, qN y x h]
  have cardp : (0 : ℝ) < Fintype.card J := by exact_mod_cast Fintype.card_pos
  set r₁ : ℝ := (Fintype.card J : ℝ)⁻¹ * ∑ j, (if Q (κ j) then (1 : ℝ) else 0) with hr₁
  have one : ml v κ C₀ 1 = r₁ := by
    simp only [ml, one_mul, hC₀, hr₁]; push_cast; congr 1; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp
  have r₁p : 0 < r₁ := by
    obtain ⟨j0⟩ := hJ
    obtain ⟨σ, h⟩ := hσ (κ j0)⁻¹ (inv_mem (hκ j0))
    have h1 := h j0
    rw [inv_mul_cancel, mul_one] at h1
    have h2 : Q (κ (σ j0)) := by
      have := (qK (κ (σ j0)) _ h1).1 (by rw [mul_inv_cancel]; exact q1)
      exact this
    refine mul_pos (inv_pos.2 cardp) (Finset.sum_pos' (fun j _ => by split_ifs <;> simp) ⟨σ j0, Finset.mem_univ _, by rw [if_pos h2]; exact one_pos⟩)
  have unit : ∀ τ : Fin n → (v.adicCompletion k)ˣ, ml v κ C₀ (dg τ) ≠ 0 → ∀ i, ‖(τ i).val‖ = 1 := by
    intro τ h i
    have : ∃ j, C₀ (dg τ * κ j) ≠ 0 := by
      by_contra hc
      push Not at hc
      exact h (by simp [ml, hc])
    obtain ⟨j, hj⟩ := this
    have hq : Q (dg τ * κ j) := by
      by_contra hc; exact hj (by simp only [hC₀, if_neg hc])
    obtain ⟨b, κ', hb, hκ', e⟩ := qS _ hq
    exact norm_eq_one_of_diagonal_mul_eq_unipotent_mul C hm τ (hκ j) hκ' hb e i
  refine ⟨J, inferInstance, κ, 1, r₁, ϖ, hJ, hκ, ⟨?_, ?_, ?_, ?_, r₁p, one⟩, hϖ, ?_⟩
  · intro y x hy
    simp only [ml, mul_assoc, cN y _ hy]
  · intro x y hy
    obtain ⟨σ, h⟩ := hσ y hy
    simp only [ml]
    congr 1
    rw [← Equiv.sum_comp σ fun j => C₀ (x * κ j)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← cK (x * κ (σ j)) _ (h j)]
    congr 1
    simp only [mul_assoc, mul_inv_cancel_left]
  · intro x
    simp only [ml]
    rw [norm_mul, norm_inv, Complex.norm_natCast]
    have : ‖∑ j, C₀ (x * κ j)‖ ≤ Fintype.card J := by
      refine (norm_sum_le _ _).trans ?_
      refine (Finset.sum_le_card_nsmul _ _ 1 fun j _ => ?_).trans (by simp)
      simp only [hC₀]; split_ifs <;> simp
    calc _ ≤ (Fintype.card J : ℝ)⁻¹ * Fintype.card J := mul_le_mul_of_nonneg_left this (inv_nonneg.2 cardp.le)
      _ = 1 := inv_mul_cancel₀ cardp.ne'
  · intro τ h i
    have u := unit τ h
    unfold rt
    rw [Units.val_mul, norm_mul, u i, one_mul, Units.val_inv_eq_inv_val, norm_inv]
    split_ifs
    · rw [u]; simp
    · simp
  · intro X L hX hL
    have z : ∀ l : Fin n → ℤ, l ≠ 0 → ml v κ C₀ (dg fun j => ϖ ^ l j) / r₁ * (q v : ℂ) ^ twoRhoPairing l * (((q v ^ (0 : ℝ) : ℝ) : ℂ) * X) ^ ∑ j, l j = 0 := by
      intro l hl
      have : ml v κ C₀ (dg fun j => ϖ ^ l j) = 0 := by
        by_contra hc
        refine hl (funext fun i => ?_)
        have := unit _ hc i
        rw [Units.val_zpow_eq_zpow_val, norm_zpow] at this
        exact zpow_right_injective₀ (norm_pos_iff.2 ϖ.ne_zero) hϖ1.ne (this.trans (zpow_zero _).symm)
      rw [this]; simp
    have h0 := hasSum_single (0 : Fin n → ℤ) (fun l hl => z l hl)
    have e := hL.unique h0
    have d1 : (dg fun j : Fin n => ϖ ^ ((0 : Fin n → ℤ) j)) = 1 := by
      apply Units.ext; show (diagonal fun i => _) = _
      simp
    rw [e, d1, one]
    have : (r₁ : ℂ) ≠ 0 := by exact_mod_cast r₁p.ne'
    simp [twoRhoPairing, this]

end GeneralLinearForms.Proofs₂.MultiplicityOneLocalData
