import Gln.AbelianVarieties.MumfordTate.TateForms.Analysis.ComplexEstimates.StripDecay
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.SymplecticFrames.Basic
import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.ThetaSections.RestrictionToLine

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

lemma dotProduct_self_le_card_mul_norm_sq (u : Fin n → ℝ) : u ⬝ᵥ u ≤ n * ‖u‖ ^ 2 := by
  calc u ⬝ᵥ u = ∑ i, u i * u i := rfl
    _ ≤ ∑ _i : Fin n, ‖u‖ ^ 2 := Finset.sum_le_sum fun i _ => by
        have h := norm_le_pi_norm u i
        rw [Real.norm_eq_abs] at h
        have h0 := abs_nonneg (u i)
        nlinarith [abs_mul_abs_self (u i)]
    _ = n * ‖u‖ ^ 2 := by simp

theorem decay (hF : Facts g) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (k : Mat ℝ (g + g)) (F) (M y : ℝ)
    (l : Fin (g + g) → ℤ) (x), IsSymplecticMatrix k → SignSec (per (cx k)) F → (∀ x, ‖F x‖ ≤ M) → 0 < y →
    y * ‖k *ᵥ zr l‖ ≤ 1 → (∀ m : ℤ, 1 / 6 ≤ |2 * RealAlternatingForm x (zr l) - m|) →
    ‖F x‖ ≤ C * M * Real.exp (-c * y ^ 2) := by
  obtain ⟨C₀, hC₀⟩ := strip_decay
  have hpi := Real.pi_pos
  have hD0 : (0 : ℝ) < 4 * ((g + g : ℕ) : ℝ) + 1 := by positivity
  refine ⟨1 / (4 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)), max C₀ (Real.exp (1 / 2)), by positivity,
    le_max_of_le_right (Real.one_le_exp (by norm_num)), ?_⟩
  intro k F M y l x hk hF' hM hy hyl hm
  obtain ⟨G, hGd, hG0, hGp, hGn⟩ := exists_quasiPeriodic_restriction_to_line hF hk hF' l x
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM x)
  have hVy : y ^ 2 * (((2:ℝ) • (k *ᵥ zr l)) ⬝ᵥ ((2:ℝ) • (k *ᵥ zr l))) ≤ 4 * ((g + g : ℕ) : ℝ) + 1 := by
    have h1 := dotProduct_self_le_card_mul_norm_sq ((2:ℝ) • (k *ᵥ zr l))
    rw [norm_smul, Real.norm_two] at h1
    have h2 : 0 ≤ y * ‖k *ᵥ zr l‖ := by positivity
    have h3 : (y * ‖k *ᵥ zr l‖) ^ 2 ≤ 1 := by nlinarith
    calc y ^ 2 * (((2:ℝ) • (k *ᵥ zr l)) ⬝ᵥ ((2:ℝ) • (k *ᵥ zr l)))
        ≤ y ^ 2 * (((g + g : ℕ) : ℝ) * (2 * ‖k *ᵥ zr l‖) ^ 2) := mul_le_mul_of_nonneg_left h1 (sq_nonneg y)
      _ = 4 * ((g + g : ℕ) : ℝ) * (y * ‖k *ᵥ zr l‖) ^ 2 := by ring
      _ ≤ 4 * ((g + g : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ ≤ 4 * ((g + g : ℕ) : ℝ) + 1 := by linarith
  by_cases hy2 : y ^ 2 < 2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)
  · have hc : 1 / (4 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) * y ^ 2 < 1 / 2 := by
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity)]; linarith
    have h1 : 1 ≤ Real.exp (1 / 2) * Real.exp (-(1 / (4 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1))) * y ^ 2) := by
      rw [← Real.exp_add]; apply Real.one_le_exp; linarith
    have h2 : 1 ≤ max C₀ (Real.exp (1 / 2)) *
        Real.exp (-(1 / (4 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1))) * y ^ 2) :=
      h1.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
    have h3 := mul_le_mul_of_nonneg_right h2 hM0
    calc ‖F x‖ ≤ M := hM x
      _ ≤ _ := by linarith
  · push_neg at hy2
    have hR : 1 ≤ y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have hb : ∀ z : ℂ, |z.im| = y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) →
        ‖G z‖ ≤ M * Real.exp (y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) / 2) := by
      intro z hz
      obtain ⟨y', hy'⟩ := hGn z
      rw [hy']
      have him : z.im ^ 2 = (y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1))) ^ 2 := by
        rw [← sq_abs, hz]
      refine mul_le_mul (hM y') (Real.exp_le_exp.mpr ?_) (Real.exp_pos _).le hM0
      rw [him]
      have ht : y ^ 2 * (((2:ℝ) • (k *ᵥ zr l)) ⬝ᵥ ((2:ℝ) • (k *ᵥ zr l))) / (4 * ((g + g : ℕ) : ℝ) + 1) ≤ 1 :=
        (div_le_one hD0).mpr hVy
      have he : Real.pi * (y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1))) ^ 2 *
          (((2:ℝ) • (k *ᵥ zr l)) ⬝ᵥ ((2:ℝ) • (k *ᵥ zr l))) =
          y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) / 2 *
          (y ^ 2 * (((2:ℝ) • (k *ᵥ zr l)) ⬝ᵥ ((2:ℝ) • (k *ᵥ zr l))) / (4 * ((g + g : ℕ) : ℝ) + 1)) := by
        field_simp; try ring
      rw [he]
      calc _ ≤ y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) / 2 * 1 :=
            mul_le_mul_of_nonneg_left ht (by positivity)
        _ = _ := mul_one _
    have := hC₀ G (2 * RealAlternatingForm x (zr l)) _ _ hGd hR hm hGp hb
    rw [hG0] at this
    calc ‖F x‖ ≤ C₀ * (M * Real.exp (y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) / 2)) *
          Real.exp (-(y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)))) := this
      _ = C₀ * M * Real.exp (y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)) / 2 +
            -(y ^ 2 / (2 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1)))) := by rw [Real.exp_add]; ring
      _ = C₀ * M * Real.exp (-(1 / (4 * Real.pi * (4 * ((g + g : ℕ) : ℝ) + 1))) * y ^ 2) := by
          congr 2
          first | ring1 | (field_simp; ring1)
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hM0)
            (Real.exp_pos _).le

lemma exists_three_pow_smul_not_dvd (l : Fin n → ℤ) (hl : l ≠ 0) :
    ∃ (j : ℕ) (l' : Fin n → ℤ), l = (3 : ℤ) ^ j • l' ∧ ∃ i, ¬ (3 : ℤ) ∣ l' i := by
  obtain ⟨i₀, hi₀⟩ : ∃ i, l i ≠ 0 := by
    by_contra h; push_neg at h; exact hl (funext h)
  have hex : ∃ j : ℕ, ¬ ∀ i, (3 : ℤ) ^ (j + 1) ∣ l i := by
    refine ⟨(l i₀).natAbs, fun h => hi₀ (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h i₀) ?_)⟩
    rw [Int.natAbs_pow]
    have := Nat.lt_pow_self (show 1 < 3 by norm_num) (n := (l i₀).natAbs + 1)
    simp only [Int.reduceAbs]
    omega
  have hmin : ∀ m, m < Nat.find hex → ∀ i, (3 : ℤ) ^ (m + 1) ∣ l i := fun m hm =>
    not_not.mp (Nat.find_min hex hm)
  have hj : ∀ i, (3 : ℤ) ^ Nat.find hex ∣ l i := by
    intro i
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; simp
    · obtain ⟨m, hm⟩ : ∃ m, Nat.find hex = m + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hm]
      exact hmin m (by omega) i
  have hspec := Nat.find_spec hex
  generalize Nat.find hex = j at hj hspec
  refine ⟨j, fun i => l i / 3 ^ j, ?_, ?_⟩
  · funext i; simp only [Pi.smul_apply, smul_eq_mul]; exact (Int.mul_ediv_cancel' (hj i)).symm
  · push_neg at hspec
    obtain ⟨i, hi⟩ := hspec
    refine ⟨i, fun h => hi ?_⟩
    obtain ⟨q, hq⟩ := h
    rw [pow_succ]
    have hq' : l i / 3 ^ j = 3 * q := hq
    exact ⟨q, by rw [← Int.mul_ediv_cancel' (hj i), hq']; ring⟩

lemma exists_not_three_dvd_transpose_mulVec (U : Mat ℤ (g + g)) (hU : IsCoprime U.det 3) (l' : Fin (g + g) → ℤ)
    (hl' : ∃ i, ¬ (3 : ℤ) ∣ l' i) : ∃ a, ¬ (3 : ℤ) ∣ (Uᵀ *ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l')) a := by
  by_contra h
  push_neg at h
  have h1 : ∀ i, (3 : ℤ) ∣ U.det * (StandardAlternatingMatrix₂ ℤ g *ᵥ l') i := by
    intro i
    have : (Uᵀ.adjugate *ᵥ (Uᵀ *ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l'))) i = U.det * (StandardAlternatingMatrix₂ ℤ g *ᵥ l') i := by
      generalize StandardAlternatingMatrix₂ ℤ g *ᵥ l' = z
      simp [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.det_transpose, Matrix.smul_mulVec]
    rw [← this]
    simp only [mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (h j) _
  have h2 : ∀ i, (3 : ℤ) ∣ (StandardAlternatingMatrix₂ ℤ g *ᵥ l') i := fun i => hU.symm.dvd_of_dvd_mul_left (h1 i)
  obtain ⟨i, hi⟩ := hl'
  apply hi
  induction i using Fin.addCases with
  | left j =>
    have := h2 (Fin.natAdd g j)
    rw [symplecticMatrix_mulVec_apply_natAdd] at this
    exact (dvd_neg).mp this
  | right j =>
    have := h2 (Fin.castAdd g j)
    rwa [symplecticMatrix_mulVec_apply_castAdd] at this

lemma one_div_six_le_dist_two_mul_symplecticForm_int (U : Mat ℤ (g + g)) (l' : Fin (g + g) → ℤ) (a : Fin (g + g)) (b : CharacteristicVector₂ (g + g))
    (ha : ¬ (3 : ℤ) ∣ (Uᵀ *ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l')) a) :
    ∀ m : ℤ, 1 / 6 ≤ |2 * RealAlternatingForm (rr 12 (U *ᵥ th a b)) (zr l') - m| := by
  have hEr : RealAlternatingForm (rr 12 (U *ᵥ th a b)) (zr l') =
      (((U *ᵥ th a b) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l') : ℤ) : ℝ) / 12 := by
    rw [symplecticForm_eq_halves, dotProduct_symplecticMatrix_mulVec]
    simp only [dotProduct, fs, sn, rr, zr]
    push_cast
    rw [sub_div, Finset.sum_div, Finset.sum_div]
    congr 1 <;> exact Finset.sum_congr rfl fun i _ => by ring
  have hN : ∃ T : ℤ, (U *ᵥ th a b) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l') = 4 * (Uᵀ *ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l')) a + 3 * T := by
    refine ⟨∑ i, ((b i : ℕ) : ℤ) * (Uᵀ *ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l')) i, ?_⟩
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, dotProduct_comm]
    simp only [th, dotProduct, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, Finset.sum_ite_eq',
      Finset.mem_univ, if_true, Finset.mul_sum, mul_assoc]
  obtain ⟨T, hT⟩ := hN
  intro m
  have hne : (U *ᵥ th a b) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l') - 6 * m ≠ 0 := by
    intro h; apply ha; omega
  have h1 : (1 : ℝ) ≤ |((((U *ᵥ th a b) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l') - 6 * m : ℤ)) : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hne
  rw [hEr]
  have h2 : 2 * ((((U *ᵥ th a b) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l') : ℤ) : ℝ) / 12) - m =
      ((((U *ᵥ th a b) ⬝ᵥ (StandardAlternatingMatrix₂ ℤ g *ᵥ l') - 6 * m : ℤ)) : ℝ) / 6 := by push_cast; ring
  rw [h2, abs_div]
  have : |(6 : ℝ)| = 6 := by norm_num
  rw [this]
  linarith

theorem decay_prod (hF : Facts g) : ∃ c C : ℝ, 0 < c ∧ 1 ≤ C ∧ ∀ (k : Mat ℝ (g + g)) (F) (M y : ℝ)
    (l : Fin (g + g) → ℤ) (U : Mat ℤ (g + g)) (β : Fin (g + g) → CharacteristicVector₂ (g + g)), IsSymplecticMatrix k →
    SignSec (per (cx k)) F → (∀ x, ‖F x‖ ≤ M) → 0 < y → l ≠ 0 → y * ‖k *ᵥ zr l‖ ≤ 1 →
    IsCoprime U.det 3 →
    ‖∏ a, F (rr 12 (U *ᵥ th a (β a)))‖ ≤ C * M ^ (g + g) * Real.exp (-c * y ^ 2) := by
  obtain ⟨c, C, hc, hC, hdec⟩ := decay hF
  refine ⟨c, C, hc, hC, ?_⟩
  intro k F M y l U β hk hF' hM hy hl hyl hU
  obtain ⟨j, l', rfl, hl'⟩ := exists_three_pow_smul_not_dvd l hl
  obtain ⟨a₀, ha₀⟩ := exists_not_three_dvd_transpose_mulVec U hU l' hl'
  have hM0 : 0 ≤ M := (norm_nonneg _).trans (hM 0)
  have hyl' : y * ‖k *ᵥ zr l'‖ ≤ 1 := by
    have hz : zr ((3 : ℤ) ^ j • l') = ((3 : ℝ) ^ j) • zr l' := by funext i; simp [zr]
    rw [hz, mulVec_smul, norm_smul] at hyl
    have h1 : (1 : ℝ) ≤ ‖(3 : ℝ) ^ j‖ := by
      rw [norm_pow, Real.norm_ofNat]; exact one_le_pow₀ (by norm_num)
    have h2 := norm_nonneg (k *ᵥ zr l')
    nlinarith
  have h0 := hdec k F M y l' (rr 12 (U *ᵥ th a₀ (β a₀))) hk hF' hM hy hyl'
    (one_div_six_le_dist_two_mul_symplecticForm_int U l' a₀ (β a₀) ha₀)
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ a₀)]
  have h2 : ∏ a ∈ Finset.univ.erase a₀, ‖F (rr 12 (U *ᵥ th a (β a)))‖ ≤ M ^ (g + g - 1) := by
    calc _ ≤ ∏ a ∈ Finset.univ.erase a₀, M :=
          Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun _ _ => hM _)
      _ = M ^ (g + g - 1) := by
          rw [Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
            Fintype.card_fin]
  have hpos : 0 < g + g := a₀.pos
  have hpow : M ^ (g + g) = M * M ^ (g + g - 1) := by
    rw [← pow_succ']; congr 1; omega
  calc _ ≤ (C * M * Real.exp (-c * y ^ 2)) * M ^ (g + g - 1) :=
        mul_le_mul h0 h2 (Finset.prod_nonneg fun _ _ => norm_nonneg _)
          (mul_nonneg (mul_nonneg (by linarith) hM0) (Real.exp_pos _).le)
    _ = C * M ^ (g + g) * Real.exp (-c * y ^ 2) := by rw [hpow]; ring

end MumfordTateTateForms
