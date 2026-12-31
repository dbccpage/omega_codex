import Mathlib
set_option autoImplicit false
open MeasureTheory
open scoped ENNReal Classical
noncomputable section
namespace ArtinGaloisProofs.a12_fin5z

theorem tsum_pi_prod {α : Type*} (g : α → ℝ≥0∞) : ∀ m : ℕ, ∑' π : Fin m → α, ∏ a, g (π a) = (∑' x, g x) ^ m
  | 0 => by simp
  | m + 1 => by
    rw [← (Fin.consEquiv fun _ : Fin (m + 1) => α).tsum_eq]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [ENNReal.tsum_prod (f := fun a (b : Fin m → α) => g a * ∏ x, g (b x))]
    simp_rw [ENNReal.tsum_mul_left, tsum_pi_prod g m, ENNReal.tsum_mul_right, pow_succ]
    ring

theorem forms_sum_ne_top {α : Type*} (cond : α → ℝ) (P : α → Prop) (hc : ∀ x, 1 ≤ cond x) (K C : ℝ)
    (hC : 0 ≤ C) (hK : ∀ Q ≥ (1 : ℝ), {x | P x ∧ cond x ≤ Q}.Finite ∧ (({x | P x ∧ cond x ≤ Q}.ncard : ℕ) : ℝ) ≤ K * Q ^ C) :
    ∑' x, (if P x then ENNReal.ofReal (cond x ^ (-(C + 2))) else 0) ≠ ⊤ := by
  set Q₀ := C + 2 with hQ₀
  have hQ0 : 0 < Q₀ := by linarith
  have hK0 : 0 ≤ K := by
    have := (hK 1 le_rfl).2
    rw [Real.one_rpow, mul_one] at this
    exact le_trans (Nat.cast_nonneg _) this
  have hpt : ∀ x, (if P x then ENNReal.ofReal (cond x ^ (-Q₀)) else 0) ≤
      ENNReal.ofReal (2 ^ Q₀) * ∑' j : ℕ, (if P x ∧ cond x ≤ 2 ^ j then ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-Q₀)) else 0) := by
    intro x
    split_ifs with hx
    · obtain ⟨j, hj1, hj2⟩ := exists_nat_pow_near (hc x) (by norm_num : (1 : ℝ) < 2)
      refine le_trans ?_ (mul_le_mul' le_rfl (ENNReal.le_tsum (j + 1)))
      rw [if_pos ⟨hx, hj2.le⟩, ← ENNReal.ofReal_mul (by positivity : (0:ℝ) ≤ 2 ^ Q₀)]
      apply ENNReal.ofReal_le_ofReal
      have h2j : (2 : ℝ) ^ (j + 1) ≤ 2 * cond x := by rw [pow_succ]; linarith
      have hpos : (0 : ℝ) < 2 ^ (j + 1) := by positivity
      have hm : (2 * cond x) ^ (-Q₀) = 2 ^ (-Q₀) * cond x ^ (-Q₀) :=
        Real.mul_rpow (by norm_num) (by linarith [hc x])
      calc cond x ^ (-Q₀) = 2 ^ Q₀ * (2 * cond x) ^ (-Q₀) := by
            rw [hm, ← mul_assoc, ← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_neg_cancel, Real.rpow_zero,
              one_mul]
        _ ≤ 2 ^ Q₀ * ((2 : ℝ) ^ (j + 1)) ^ (-Q₀) := by
            exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hpos h2j (by linarith))
              (Real.rpow_nonneg (by norm_num) _)
    · exact bot_le
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hpt)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_comm]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top ?_
  have hsh : ∀ j : ℕ, ∑' x, (if P x ∧ cond x ≤ 2 ^ j then ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-Q₀)) else 0) ≤
      ENNReal.ofReal K * (1 / 4 : ℝ≥0∞) ^ j := by
    intro j
    have hfin := (hK (2 ^ j) (one_le_pow₀ (by norm_num))).1
    have hcard := (hK (2 ^ j) (one_le_pow₀ (by norm_num))).2
    rw [tsum_eq_sum (s := hfin.toFinset) (fun x hx => if_neg (by simpa using hx))]
    have hc1 : ∀ x ∈ hfin.toFinset, (if P x ∧ cond x ≤ 2 ^ j then ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-Q₀)) else 0) =
        ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-Q₀)) := fun x hx => if_pos (by simpa using hx)
    rw [Finset.sum_congr rfl hc1, Finset.sum_const, nsmul_eq_mul]
    rw [← Set.ncard_eq_toFinset_card _ hfin]
    have h4 : ((2 : ℝ) ^ j) ^ (-Q₀) * (2 ^ j) ^ C = ((1 : ℝ) / 4) ^ j := by
      rw [← Real.rpow_add (by positivity), hQ₀, show -(C + 2) + C = (-2 : ℝ) by ring,
        Real.rpow_neg (by positivity), Real.rpow_two, ← pow_mul, one_div, inv_pow]
      congr 1
      rw [mul_comm, pow_mul]; norm_num
    calc ((({x | P x ∧ cond x ≤ 2 ^ j}.ncard : ℕ) : ℝ≥0∞)) * ENNReal.ofReal (((2 : ℝ) ^ j) ^ (-Q₀))
        = ENNReal.ofReal (({x | P x ∧ cond x ≤ 2 ^ j}.ncard : ℝ) * ((2 : ℝ) ^ j) ^ (-Q₀)) := by
          rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (K * ((2 : ℝ) ^ j) ^ C * ((2 : ℝ) ^ j) ^ (-Q₀)) := by
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_right hcard (by positivity)
      _ = ENNReal.ofReal K * (1 / 4 : ℝ≥0∞) ^ j := by
          rw [mul_assoc, mul_comm (((2 : ℝ) ^ j) ^ C), h4, ENNReal.ofReal_mul hK0, ENNReal.ofReal_pow (by norm_num)]
          congr 2
          rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num)]; simp
  refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hsh)
  rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  refine ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.inv_ne_top.2 ?_)
  exact (tsub_pos_of_lt (by norm_num : (1 / 4 : ℝ≥0∞) < 1)).ne'

theorem lint_prod (Q : ℝ) (hQ : 1 < Q) (m : ℕ) :
    ∫⁻ t : Fin m → ℝ, ∏ a, ENNReal.ofReal ((1 + |t a|) ^ (-Q)) =
      (ENNReal.ofReal (∫ x : ℝ, (1 + |x|) ^ (-Q))) ^ m := by
  have hi : Integrable (fun x : ℝ => (1 + |x|) ^ (-Q)) := by
    have := integrable_one_add_norm (E := ℝ) (μ := volume) (r := Q) (by simpa using hQ)
    simpa [Real.norm_eq_abs] using this
  have hprod : Integrable (fun t : Fin m → ℝ => ∏ a, (1 + |t a|) ^ (-Q)) (Measure.pi fun _ => volume) :=
    Integrable.fintype_prod (f := fun _ x => (1 + |x|) ^ (-Q)) fun _ => hi
  have e1 : (fun t : Fin m → ℝ => ∏ a, ENNReal.ofReal ((1 + |t a|) ^ (-Q))) =
      fun t => ENNReal.ofReal (∏ a, (1 + |t a|) ^ (-Q)) := by
    funext t; rw [ENNReal.ofReal_prod_of_nonneg]; intro a _; positivity
  rw [e1, ← ofReal_integral_eq_lintegral_ofReal (by simpa [volume_pi] using hprod)
    (ae_of_all _ fun t => Finset.prod_nonneg fun a _ => by positivity)]
  rw [show (volume : Measure (Fin m → ℝ)) = Measure.pi fun _ => volume from rfl,
    integral_fintype_prod_eq_prod (f := fun _ x => (1 + |x|) ^ (-Q))]
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.ofReal_pow]
  exact integral_nonneg fun x => by positivity
end ArtinGaloisProofs.a12_fin5z
