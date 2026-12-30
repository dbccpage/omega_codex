import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.SeriesPairing.Defs

open Complex Matrix Fintype Metric
noncomputable section
namespace MumfordTateTateForms.LU
theorem four_tail {s : ℕ} (c : (Fin s → ℤ) → ℂ) {a b : ℝ} (hb : 1 ≤ b) (hc : ∀ l, ‖c l‖ ≤ Real.exp (a - (∑ i, (l i : ℝ) ^ 2) / b)) (y : Fin s → ℂ) (hy : ‖y‖ ≤ 2)
    {G : ℂ} (h : HasSum (fun l => c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y))) G) (L : ℕ) :
    ‖G - ∑ l ∈ Fintype.piFinset fun _ => Finset.Icc (-L : ℤ) L, c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y))‖ ≤ Real.exp (a - L ^ 2 / (2 * b) + 115 * s * b) := by
  classical
  have hb0 : 0 < b := by linarith
  have h2b : (0:ℝ) < 2 * b := mul_pos two_pos hb0
  set B := Fintype.piFinset fun _ : Fin s => Finset.Icc (-L : ℤ) L with hB
  have hcoord : ∀ S : Finset ℤ, ∑ t ∈ S, Real.exp (113 * b - |(t : ℝ)|) ≤ Real.exp (115 * b) := by
    intro S
    have he1 : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1:ℝ)]
    have hm : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; norm_num
    have hr0 : 0 ≤ Real.exp (-1) := (Real.exp_pos _).le
    have hr1 : Real.exp (-1) ≤ 1 / 2 := by nlinarith
    have hgeo : HasSum (fun n : ℕ => Real.exp (-1) ^ n) (1 - Real.exp (-1))⁻¹ :=
      hasSum_geometric_of_lt_one hr0 (by linarith)
    have hu1 : HasSum (fun n : ℕ => Real.exp (-|((n : ℤ) : ℝ)|)) (1 - Real.exp (-1))⁻¹ := by
      convert hgeo using 1; funext n; rw [← Real.exp_nat_mul]; congr 1; simp
    have hu2 : HasSum (fun n : ℕ => Real.exp (-|((-(n : ℤ) : ℤ) : ℝ)|)) (1 - Real.exp (-1))⁻¹ := by
      convert hgeo using 1; funext n; rw [← Real.exp_nat_mul]; congr 1; simp
    have hu := HasSum.of_nat_of_neg (f := fun t : ℤ => Real.exp (-|(t : ℝ)|)) hu1 hu2
    have hinv : (1 - Real.exp (-1))⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    have hS3 : ∑ t ∈ S, Real.exp (-|(t : ℝ)|) ≤ 3 := by
      refine (hu.summable.sum_le_tsum S fun _ _ => (Real.exp_pos _).le).trans ?_
      rw [hu.tsum_eq]
      simp only [Int.cast_zero, abs_zero, neg_zero, Real.exp_zero]
      linarith
    have h3 : (3:ℝ) ≤ Real.exp (2 * b) := by linarith [Real.add_one_le_exp (2 * b)]
    calc ∑ t ∈ S, Real.exp (113 * b - |(t : ℝ)|)
          = Real.exp (113 * b) * ∑ t ∈ S, Real.exp (-|(t : ℝ)|) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Real.exp_add]; congr 1
      _ ≤ Real.exp (113 * b) * Real.exp (2 * b) := by gcongr; linarith
      _ = Real.exp (115 * b) := by rw [← Real.exp_add]; congr 1; ring
  have hterm : ∀ l, l ∉ B → ‖c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y))‖ ≤
      Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) * ∏ i, Real.exp (113 * b - |((l i : ℤ) : ℝ)|) := by
    intro l hl
    obtain ⟨i0, hi0⟩ : ∃ i, l i ∉ Finset.Icc (-(L:ℤ)) L := by
      by_contra hcon; push_neg at hcon; exact hl (Fintype.mem_piFinset.2 hcon)
    have h1 : (L : ℤ) < |l i0| := by
      rw [Finset.mem_Icc] at hi0
      rcases le_or_gt 0 (l i0) with h | h
      · rw [abs_of_nonneg h]; omega
      · rw [abs_of_neg h]; omega
    have h2 : (L : ℝ) ≤ |((l i0 : ℤ) : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast h1.le
    obtain ⟨S, hS⟩ : ∃ S, ∑ i, |((l i : ℤ) : ℝ)| = S := ⟨_, rfl⟩
    obtain ⟨Q, hQ⟩ : ∃ Q, ∑ i, ((l i : ℤ) : ℝ) ^ 2 = Q := ⟨_, rfl⟩
    have hL : (L : ℝ) ^ 2 ≤ Q := by
      have h3 : (L : ℝ) ^ 2 ≤ ((l i0 : ℤ) : ℝ) ^ 2 := by
        rw [← sq_abs ((l i0 : ℤ) : ℝ)]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      rw [← hQ]
      exact h3.trans (Finset.single_le_sum (f := fun i => ((l i : ℤ) : ℝ) ^ 2)
        (fun i _ => sq_nonneg _) (Finset.mem_univ i0))
    have hS0 : 0 ≤ S := by rw [← hS]; exact Finset.sum_nonneg fun i _ => abs_nonneg _
    have hdot : ‖zc l ⬝ᵥ y‖ ≤ S * 2 := by
      rw [← hS, Finset.sum_mul]
      simp only [dotProduct, zc]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [norm_mul, Complex.norm_intCast]
      exact mul_le_mul_of_nonneg_left ((norm_le_pi_norm y i).trans hy) (abs_nonneg _)
    have hnI : ‖(2 * Real.pi * I : ℂ)‖ = 2 * Real.pi := by simp [abs_of_pos Real.pi_pos]
    have hexp : ‖exp (2 * Real.pi * I * (zc l ⬝ᵥ y))‖ ≤ Real.exp (14 * S) := by
      rw [Complex.norm_exp]
      apply Real.exp_le_exp.2
      have hre := Complex.re_le_norm (2 * Real.pi * I * (zc l ⬝ᵥ y))
      rw [norm_mul, hnI] at hre
      have hpi := Real.pi_lt_d2
      have hpi0 := Real.pi_pos
      nlinarith [mul_le_mul_of_nonneg_left hdot (by positivity : (0:ℝ) ≤ 2 * Real.pi)]
    have hx : ∀ i, 15 * |((l i : ℤ) : ℝ)| - ((l i : ℤ) : ℝ) ^ 2 / (2 * b) ≤ 113 * b := by
      intro i
      have hq : ((l i : ℤ) : ℝ) ^ 2 / (2 * b) * (2 * b) = ((l i : ℤ) : ℝ) ^ 2 := div_mul_cancel₀ _ h2b.ne'
      nlinarith [sq_nonneg (|((l i : ℤ) : ℝ)| - 15 * b), sq_abs ((l i : ℤ) : ℝ),
        abs_nonneg ((l i : ℤ) : ℝ), mul_pos hb0 hb0]
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hx i
    have e1 : ∑ i, (113 * b - |((l i : ℤ) : ℝ)|) = s * (113 * b) - S := by
      rw [Finset.sum_sub_distrib, hS]; simp
    have e2 : ∑ i, (15 * |((l i : ℤ) : ℝ)| - ((l i : ℤ) : ℝ) ^ 2 / (2 * b)) = 15 * S - Q / (2 * b) := by
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div, hS, hQ]
    have hsc : ∑ _i : Fin s, (113 * b) = s * (113 * b) := by simp
    have e3 : Q / b = 2 * (Q / (2 * b)) := by rw [← mul_div_assoc, mul_div_mul_left _ _ two_ne_zero]
    have e4 : (L:ℝ) ^ 2 / (2 * b) ≤ Q / (2 * b) := div_le_div_of_nonneg_right hL h2b.le
    rw [e2, hsc] at hsum
    have hcl := hc l
    rw [hQ] at hcl
    calc ‖c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y))‖ ≤ Real.exp (a - Q / b) * Real.exp (14 * S) := by
          rw [norm_mul]; exact mul_le_mul hcl hexp (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp (a - Q / b + 14 * S) := (Real.exp_add _ _).symm
      _ ≤ Real.exp (a - (L:ℝ) ^ 2 / (2 * b) + ∑ i, (113 * b - |((l i : ℤ) : ℝ)|)) := by
          apply Real.exp_le_exp.2
          rw [e1, e3]; linarith
      _ = Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) * ∏ i, Real.exp (113 * b - |((l i : ℤ) : ℝ)|) := by
          rw [Real.exp_add, Real.exp_sum]
  have h2 : HasSum (fun l => if l ∈ B then c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y)) else 0)
      (∑ l ∈ B, c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y))) := by
    have h2' : HasSum (fun l => if l ∈ B then c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y)) else 0)
        (∑ l ∈ B, if l ∈ B then c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y)) else 0) :=
      hasSum_sum_of_ne_finset_zero fun l hl => if_neg hl
    convert h2' using 1
    exact (Finset.sum_congr rfl fun l hl => if_pos hl).symm
  have hg : HasSum (fun l => if l ∈ B then 0 else c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y)))
      (G - ∑ l ∈ B, c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y))) := by
    convert h.sub h2 using 1
    funext l; split_ifs <;> simp
  have hK0 : 0 ≤ Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) := (Real.exp_pos _).le
  refine le_of_tendsto' hg.norm fun T => ?_
  have hsub : T ⊆ Fintype.piFinset (fun i => T.image (fun l : Fin s → ℤ => l i)) :=
    fun l hl => Fintype.mem_piFinset.2 fun i => Finset.mem_image_of_mem _ hl
  calc ‖∑ l ∈ T, (if l ∈ B then 0 else c l * exp (2 * Real.pi * I * (zc l ⬝ᵥ y)))‖
        ≤ ∑ l ∈ T, Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) * ∏ i, Real.exp (113 * b - |((l i : ℤ) : ℝ)|) := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun l _ => ?_)
        split_ifs with hl
        · rw [norm_zero]; exact mul_nonneg hK0 (Finset.prod_nonneg fun i _ => (Real.exp_pos _).le)
        · exact hterm l hl
    _ = Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) * ∑ l ∈ T, ∏ i, Real.exp (113 * b - |((l i : ℤ) : ℝ)|) := by
        rw [Finset.mul_sum]
    _ ≤ Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) * ∑ l ∈ Fintype.piFinset (fun i => T.image (fun l : Fin s → ℤ => l i)),
          ∏ i, Real.exp (113 * b - |((l i : ℤ) : ℝ)|) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg hsub
          fun l _ _ => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le) hK0
    _ = Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) * ∏ i, ∑ t ∈ T.image (fun l : Fin s → ℤ => l i), Real.exp (113 * b - |(t : ℝ)|) := by
        congr 1
        exact (Finset.prod_univ_sum (fun i => T.image (fun l : Fin s → ℤ => l i))
          (fun _ t => Real.exp (113 * b - |(t : ℝ)|))).symm
    _ ≤ Real.exp (a - (L:ℝ) ^ 2 / (2 * b)) * ∏ _i : Fin s, Real.exp (115 * b) :=
        mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun i _ => Finset.sum_nonneg fun t _ => (Real.exp_pos _).le)
          fun i _ => hcoord _) hK0
    _ = Real.exp (a - L ^ 2 / (2 * b) + 115 * s * b) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
        congr 1; ring

end MumfordTateTateForms.LU
