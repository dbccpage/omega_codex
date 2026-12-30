import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.IdeleLocalComponents
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ConverseTheoremPreliminaries

theorem mx_eq_exp_abs_log {x : ℝ} (hx : 0 < x) : mx x = Real.exp |Real.log x| := by
  unfold mx
  rcases le_total 1 x with h | h
  · have h1 : 0 ≤ Real.log x := Real.log_nonneg h
    rw [abs_of_nonneg h1, Real.exp_log hx, max_eq_left]
    exact (inv_le_one_of_one_le₀ h).trans h
  · have h1 : Real.log x ≤ 0 := Real.log_nonpos hx.le h
    rw [abs_of_nonpos h1, Real.exp_neg, Real.exp_log hx, max_eq_right]
    exact h.trans ((one_le_inv₀ hx).2 h)

theorem one_le_maxInv_of_pos {x : ℝ} (hx : 0 < x) : 1 ≤ mx x := by
  rw [mx_eq_exp_abs_log hx]; exact Real.one_le_exp (abs_nonneg _)

theorem abs_sub_le_sum_Ico (f : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    |f a - f b| ≤ ∑ i ∈ Finset.Ico a b, |f i - f (i + 1)| := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ b hab ih =>
    rw [Finset.sum_Ico_succ_top hab]
    calc |f a - f (b + 1)| ≤ |f a - f b| + |f b - f (b + 1)| := abs_sub_le _ _ _
      _ ≤ _ := by linarith

section
variable {K : Type} [NormedField K] {n : ℕ}

theorem npos (u : Kˣ) : 0 < ‖u.val‖ := norm_pos_iff.2 u.ne_zero

theorem torusHeight_le_prod_maxInv_pow (t : Fin n → Kˣ) (j0 : Fin n) (h0 : t j0 = 1) :
    hgt t ≤ ∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖ ^ n := by
  set f : ℕ → ℝ := fun i => if h : i < n then Real.log ‖(t ⟨i, h⟩).val‖ else 0 with hf
  have hfi : ∀ i : Fin n, f i.val = Real.log ‖(t i).val‖ := fun i => by simp only [hf, dif_pos i.isLt]
  set P := ∑ i ∈ Finset.range (n - 1), |f i - f (i + 1)| with hP
  have hj0 : f j0.val = 0 := by rw [hfi, h0]; simp
  have c1 : ∀ j : Fin n, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ Real.exp P := by
    intro j
    have e : max ‖(t j).val‖ ‖(t j).val‖⁻¹ = mx ‖(t j).val‖ := rfl
    rw [e, mx_eq_exp_abs_log (npos _), ← hfi]
    refine Real.exp_le_exp.2 ?_
    have hsub : ∀ a b, b ≤ n - 1 → Finset.Ico a b ⊆ Finset.range (n - 1) := fun a b hb x hx => by
      simp only [Finset.mem_Ico, Finset.mem_range] at hx ⊢; omega
    rcases le_total j.val j0.val with h | h
    · have := abs_sub_le_sum_Ico f _ _ h
      rw [hj0, sub_zero] at this
      exact this.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub _ _ (by omega)) fun _ _ _ => abs_nonneg _)
    · have := abs_sub_le_sum_Ico f _ _ h
      rw [hj0, zero_sub, abs_neg] at this
      exact this.trans (Finset.sum_le_sum_of_subset_of_nonneg (hsub _ _ (by omega)) fun _ _ _ => abs_nonneg _)
  set g : ℕ → ℝ := fun i => if i + 1 < n then |f i - f (i + 1)| else 0 with hg
  have e0 : ∑ i : Fin n with i.val + 1 < n, |f i.val - f (i.val + 1)| = ∑ i : Fin n, g i.val := by
    rw [Finset.sum_filter]
  have e1 : ∑ i : Fin n, g i.val = ∑ i ∈ Finset.range n, g i := Fin.sum_univ_eq_sum_range g n
  have e2 : ∑ i ∈ Finset.range n, g i = P := by
    simp only [hg]
    rw [← Finset.sum_filter, hP]
    congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
  have c2 : ∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖ = Real.exp P := by
    rw [← e2, ← e1, ← e0, Real.exp_sum]
    refine Finset.prod_congr rfl fun i hi => ?_
    have hi' : i.val + 1 < n := (Finset.mem_filter.1 hi).2
    rw [mx_eq_exp_abs_log (npos _)]
    congr 2
    have hf1 : f (i.val + 1) = Real.log ‖(t ⟨i.val + 1, hi'⟩).val‖ := by simp only [hf, dif_pos hi']
    rw [hfi, hf1]
    unfold rt
    rw [dif_pos hi', Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      Real.log_mul (npos _).ne' (inv_pos.2 (npos _)).ne', Real.log_inv]
    ring
  calc hgt t = ∏ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ := rfl
    _ ≤ ∏ _j : Fin n, Real.exp P :=
        Finset.prod_le_prod₀ (fun j _ => (npos (t j)).le.trans (le_max_left _ _)) fun j _ => c1 j
    _ = (Real.exp P) ^ n := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ = _ := by rw [← c2, Finset.prod_pow]
end

end GeneralLinearForms.GodementJacquet.IdeleLocalComponents
