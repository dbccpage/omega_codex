import Gln.AutomorphicForms.GeneralLinear.GodementJacquet.IsobaricUniqueness
import Gln.AutomorphicForms.GeneralLinear.Proofs.MirabolicExpansion.Factorization.TorusUnits

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.GodementJacquet.HeightSimpleRootBound
open GeneralLinearForms.Proofs₂
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries

theorem maxInv_eq_exp_abs_log (x : ℝ) (hx : 0 < x) : mx x = Real.exp |Real.log x| := by
  unfold mx
  rw [abs_eq_max_neg, Real.exp_monotone.map_max, Real.exp_log hx, Real.exp_neg, Real.exp_log hx]

theorem abs_sub_le_sum_consecutive (n : ℕ) (f : ℕ → ℝ) (a b : ℕ) (ha : a < n) (hb : b < n) :
    |f a - f b| ≤ ∑ i : Fin n with i.val + 1 < n, |f i - f (i + 1)| := by
  wlog h : a ≤ b generalizing a b
  · rw [abs_sub_comm]; exact this b a hb ha (le_of_not_ge h)
  have h1 := dist_le_Ico_sum_dist f h
  simp only [Real.dist_eq] at h1
  refine h1.trans ?_
  rw [Finset.sum_filter, Fin.sum_univ_eq_sum_range (fun i => if i + 1 < n then |f i - f (i + 1)| else 0) n,
    ← Finset.sum_filter]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i hi => ?_) (fun _ _ _ => abs_nonneg _)
  simp only [Finset.mem_Ico] at hi
  simp only [Finset.mem_filter, Finset.mem_range]; omega

section
variable {K : Type} [NormedField K] {n : ℕ}
theorem pos (u : Kˣ) : 0 < ‖u.val‖ := norm_pos_iff.2 u.ne_zero

theorem one_le_P (t : Fin n → Kˣ) : 1 ≤ ∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖ :=
  Finset.prod_induction _ (fun x => 1 ≤ x) (fun _ _ => one_le_mul_of_one_le_of_one_le) le_rfl
    fun i _ => by rw [maxInv_eq_exp_abs_log _ (pos _)]; exact Real.one_le_exp (abs_nonneg _)

theorem torusHeight_le_pow_prod_maxInv (t : Fin n → Kˣ) (j0 : Fin n) (h0 : t j0 = 1) :
    hgt t ≤ (∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖) ^ n := by
  let f : ℕ → ℝ := fun m => if h : m < n then Real.log ‖(t ⟨m, h⟩).val‖ else 0
  have hf : ∀ j : Fin n, f j = Real.log ‖(t j).val‖ := fun j => by simp only [f, dif_pos j.2]
  have hr : ∀ i : Fin n, i.val + 1 < n → Real.log ‖(rt t i).val‖ = f i - f (i + 1) := by
    intro i hi
    simp only [f, dif_pos i.2, dif_pos hi]
    unfold rt
    rw [dif_pos hi, Units.val_mul, norm_mul, Units.val_inv_eq_inv_val, norm_inv,
      Real.log_mul (pos _).ne' (inv_ne_zero (pos _).ne'), Real.log_inv, sub_eq_add_neg]
  have hP : ∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖ =
      Real.exp (∑ i : Fin n with i.val + 1 < n, |f i - f (i + 1)|) := by
    rw [Real.exp_sum]; refine Finset.prod_congr rfl fun i hi => ?_
    rw [maxInv_eq_exp_abs_log _ (pos _), hr i (Finset.mem_filter.1 hi).2]
  rw [hP]
  unfold hgt
  have key : ∀ j, max ‖(t j).val‖ ‖(t j).val‖⁻¹ ≤ Real.exp (∑ i : Fin n with i.val + 1 < n, |f i - f (i + 1)|) := fun j => by
    change mx _ ≤ _
    rw [maxInv_eq_exp_abs_log _ (pos _), Real.exp_le_exp]
    have := abs_sub_le_sum_consecutive n f j j0 j.2 j0.2
    rwa [hf, hf j0, h0, Units.val_one, norm_one, Real.log_one, sub_zero] at this
  calc _ ≤ ∏ j : Fin n, Real.exp (∑ i : Fin n with i.val + 1 < n, |f i - f (i + 1)|) :=
        Finset.prod_le_prod₀ (fun _ _ => le_max_of_le_left (norm_nonneg _)) (fun j _ => key j)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
end

theorem loc (n : ℕ) (W : GL (Fin n) ℝ → ℂ) (r r' : ℕ) (hr : n * r ≤ r') (C : ℝ) (N : ℕ) (B : ℝ)
    (h : ∀ (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ), Uni y → HasEntriesBoundedBy C o →
      ‖W (y * dg t * o)‖ * ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N ≤ B * hgt t ^ r)
    (y : GL (Fin n) ℝ) (t : Fin n → ℝˣ) (o : GL (Fin n) ℝ) (hy : Uni y) (ho : HasEntriesBoundedBy C o) (j0 : Fin n) (h0 : t j0 = 1) :
    ‖W (y * dg t * o)‖ ≤ |B| * ∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖ ^ r' * ((1 + ‖(rt t i).val‖) ^ N)⁻¹ := by
  have hD : 0 < ∏ i : Fin n with i.val + 1 < n, (1 + ‖(rt t i).val‖) ^ N :=
    Finset.prod_pos fun i _ => by positivity
  rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_inv_distrib, ← mul_assoc, ← div_eq_mul_inv, le_div_iff₀ hD]
  refine (h y t o hy ho).trans ?_
  have hh : 0 ≤ hgt t := Finset.prod_nonneg fun _ _ => le_max_of_le_left (norm_nonneg _)
  calc B * hgt t ^ r ≤ |B| * hgt t ^ r := mul_le_mul_of_nonneg_right (le_abs_self B) (by positivity)
    _ ≤ |B| * ((∏ i : Fin n with i.val + 1 < n, mx ‖(rt t i).val‖) ^ n) ^ r :=
        mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (torusHeight_le_pow_prod_maxInv t j0 h0) r) (abs_nonneg B)
    _ ≤ _ := by
        rw [← pow_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (one_le_P t) hr) (abs_nonneg B)

theorem norm_adeleRealComponent_le {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (τ : k →+* ℂ) (x : Ad k) : ‖grA τ x‖ ≤ ‖pinf x‖ := by
  generalize hz : pinf x = z
  have e : grA τ x = z.1 ⟨InfinitePlace.mk τ, IsTotallyReal.isReal _⟩ := by rw [← hz]; rfl
  rw [e]
  exact le_trans (norm_le_pi_norm z.1 _) (norm_fst_le z)

end GeneralLinearForms.GodementJacquet.HeightSimpleRootBound
