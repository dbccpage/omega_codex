import Gln.AbelianVarieties.MumfordTate.TateForms.AbelianVarieties.AuxiliaryFunctions.Defs

open Complex

namespace MumfordTateTateForms

variable {g : ℕ}

noncomputable def CRank_N (X : Co g) (x : Fin (g + g) → ℝ) : ℝ := ∑ β, ‖X β x‖ ^ 2

theorem CRank_N_nonneg (X : Co g) (x : Fin (g + g) → ℝ) : 0 ≤ CRank_N X x :=
  Finset.sum_nonneg fun _ _ => by positivity

noncomputable def CRank_K (g : ℕ) : ℝ := √(Fintype.card (CharacteristicVector₂ (g + g)) : ℝ)

noncomputable def GaussianIntRound (z : ℂ) : GaussianInt := ⟨round z.re, round z.im⟩

theorem norm_gaussianIntRound_sub_le_one (z : ℂ) : ‖(GaussianIntRound z : ℂ) - z‖ ≤ 1 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  have h1 := abs_sub_round z.re
  have h2 := abs_sub_round z.im
  rw [abs_sub_comm] at h1 h2
  have hre : ((GaussianIntRound z : ℂ) - z).re = (round z.re : ℝ) - z.re := by
    simp [GaussianIntRound, GaussianInt.toComplex_def]
  have him : ((GaussianIntRound z : ℂ) - z).im = (round z.im : ℝ) - z.im := by
    simp [GaussianIntRound, GaussianInt.toComplex_def]
  rw [hre, him]
  linarith

noncomputable def CRank_co (M : ℝ) (X : Co g) (x : Fin (g + g) → ℝ) (β : CharacteristicVector₂ (g + g)) : GaussianInt :=
  GaussianIntRound (((M / √(CRank_N X x) : ℝ) : ℂ) * (starRingEnd ℂ) (X β x))

theorem CRank_cs {ι : Type} [Fintype ι] (f h : ι → ℂ) :
    ‖∑ i, f i * h i‖ ≤ √(∑ i, ‖f i‖ ^ 2) * √(∑ i, ‖h i‖ ^ 2) := by
  refine (norm_sum_le _ _).trans ?_
  simp only [norm_mul]
  rw [← Real.sqrt_mul (Finset.sum_nonneg fun i _ => by positivity)]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)

theorem CRank_sum_norm_le {ι : Type} [Fintype ι] (h : ι → ℂ) :
    ∑ i, ‖h i‖ ≤ √(Fintype.card ι : ℝ) * √(∑ i, ‖h i‖ ^ 2) := by
  have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ => (1 : ℝ)) (fun i => ‖h i‖)
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at this
  rw [← Real.sqrt_mul (by positivity)]
  exact Real.le_sqrt_of_sq_le this

theorem CRank_decomp (M : ℝ) (X : Co g) (x : Fin (g + g) → ℝ) (Y : CharacteristicVector₂ (g + g) → ℂ) :
    ∃ err : ℂ, ∑ β, (CRank_co M X x β : ℂ) * Y β =
      ((M / √(CRank_N X x) : ℝ) : ℂ) * ∑ β, (starRingEnd ℂ) (X β x) * Y β + err ∧
      ‖err‖ ≤ CRank_K g * √(∑ β, ‖Y β‖ ^ 2) := by
  set t : CharacteristicVector₂ (g + g) → ℂ := fun β => ((M / √(CRank_N X x) : ℝ) : ℂ) * (starRingEnd ℂ) (X β x)
  refine ⟨∑ β, ((CRank_co M X x β : ℂ) - t β) * Y β, ?_, ?_⟩
  · rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp only [t]
    ring
  · calc ‖∑ β, ((CRank_co M X x β : ℂ) - t β) * Y β‖
        ≤ ∑ β, ‖(CRank_co M X x β : ℂ) - t β‖ * ‖Y β‖ :=
          (norm_sum_le _ _).trans (le_of_eq (Finset.sum_congr rfl fun β _ => norm_mul _ _))
      _ ≤ ∑ β, ‖Y β‖ := Finset.sum_le_sum fun β _ => by
          have := norm_gaussianIntRound_sub_le_one (t β)
          have h0 := norm_nonneg (Y β)
          calc ‖(CRank_co M X x β : ℂ) - t β‖ * ‖Y β‖ ≤ 1 * ‖Y β‖ :=
                mul_le_mul_of_nonneg_right this h0
            _ = ‖Y β‖ := one_mul _
      _ ≤ CRank_K g * √(∑ β, ‖Y β‖ ^ 2) := CRank_sum_norm_le Y

theorem CRank_main (M : ℝ) (hM : 0 ≤ M) (X : Co g) (x : Fin (g + g) → ℝ) (hN : 0 < CRank_N X x) :
    (M - CRank_K g) * √(CRank_N X x) ≤ ‖∑ β, (CRank_co M X x β : ℂ) * X β x‖ := by
  obtain ⟨err, he, hb⟩ := CRank_decomp M X x (fun β => X β x)
  rw [he]
  have hs : ∑ β, (starRingEnd ℂ) (X β x) * X β x = ((CRank_N X x : ℝ) : ℂ) := by
    simp only [CRank_N, Complex.conj_mul']
    push_cast
    rfl
  rw [hs, ← Complex.ofReal_mul, div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
  have h1 : ‖((M * √(CRank_N X x) : ℝ) : ℂ)‖ = M * √(CRank_N X x) := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h2 := norm_sub_le (((M * √(CRank_N X x) : ℝ) : ℂ) + err) err
  rw [add_sub_cancel_right, h1] at h2
  change ‖err‖ ≤ CRank_K g * √(CRank_N X x) at hb
  rw [sub_mul]
  linarith

theorem CRank_angle (M : ℝ) (hM : 0 ≤ M) (X : Co g) (x : Fin (g + g) → ℝ) (hN : 0 < CRank_N X x)
    (Y : CharacteristicVector₂ (g + g) → ℂ) {c : ℝ} (hc : c ≤ 1)
    (hA : ‖∑ β, (starRingEnd ℂ) (X β x) * Y β‖ ^ 2 ≤ (1 - c) * (CRank_N X x * ∑ β, ‖Y β‖ ^ 2)) :
    ‖∑ β, (CRank_co M X x β : ℂ) * Y β‖ ≤ (M * √(1 - c) + CRank_K g) * √(∑ β, ‖Y β‖ ^ 2) := by
  obtain ⟨err, he, hb⟩ := CRank_decomp M X x Y
  rw [he]
  refine (norm_add_le _ _).trans ?_
  have hs : ‖∑ β, (starRingEnd ℂ) (X β x) * Y β‖ ≤
      √(1 - c) * √(CRank_N X x) * √(∑ β, ‖Y β‖ ^ 2) := by
    rw [← Real.sqrt_mul (by linarith), ← Real.sqrt_mul (by nlinarith [CRank_N_nonneg X x])]
    exact Real.le_sqrt_of_sq_le (by rw [mul_assoc]; exact hA)
  have hpos : 0 < √(CRank_N X x) := Real.sqrt_pos.mpr hN
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have : M / √(CRank_N X x) * ‖∑ β, (starRingEnd ℂ) (X β x) * Y β‖ ≤
      M * √(1 - c) * √(∑ β, ‖Y β‖ ^ 2) := by
    calc M / √(CRank_N X x) * ‖∑ β, (starRingEnd ℂ) (X β x) * Y β‖
        ≤ M / √(CRank_N X x) * (√(1 - c) * √(CRank_N X x) * √(∑ β, ‖Y β‖ ^ 2)) :=
          mul_le_mul_of_nonneg_left hs (by positivity)
      _ = M * √(1 - c) * √(∑ β, ‖Y β‖ ^ 2) := by field_simp
  nlinarith

theorem CRank_gen (M : ℝ) (hM : 0 ≤ M) (X : Co g) (x : Fin (g + g) → ℝ) (hN : 0 < CRank_N X x)
    (Y : CharacteristicVector₂ (g + g) → ℂ) :
    ‖∑ β, (CRank_co M X x β : ℂ) * Y β‖ ≤ (M + CRank_K g) * √(∑ β, ‖Y β‖ ^ 2) := by
  have h := CRank_angle M hM X x hN Y (c := 0) (by norm_num) (by
    have := CRank_cs (fun β => (starRingEnd ℂ) (X β x)) Y
    simp only [Complex.norm_conj] at this
    rw [sub_zero, one_mul]
    have h0 := norm_nonneg (∑ β, (starRingEnd ℂ) (X β x) * Y β)
    calc ‖∑ β, (starRingEnd ℂ) (X β x) * Y β‖ ^ 2
        ≤ (√(∑ β, ‖X β x‖ ^ 2) * √(∑ β, ‖Y β‖ ^ 2)) ^ 2 := pow_le_pow_left₀ h0 this 2
      _ = CRank_N X x * ∑ β, ‖Y β‖ ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => by positivity), Real.sq_sqrt (by positivity)]; rfl)
  simpa using h

theorem CRank_co_norm (M : ℝ) (hM : 0 ≤ M) (X : Co g) (x : Fin (g + g) → ℝ) (β : CharacteristicVector₂ (g + g)) :
    ‖(CRank_co M X x β : ℂ)‖ ≤ M + 1 := by
  have h1 := norm_gaussianIntRound_sub_le_one (((M / √(CRank_N X x) : ℝ) : ℂ) * (starRingEnd ℂ) (X β x))
  have h2 : ‖((M / √(CRank_N X x) : ℝ) : ℂ) * (starRingEnd ℂ) (X β x)‖ ≤ M := by
    rw [norm_mul, Complex.norm_real, Complex.norm_conj, Real.norm_of_nonneg (by positivity)]
    have hX : ‖X β x‖ ≤ √(CRank_N X x) := Real.le_sqrt_of_sq_le
      (Finset.single_le_sum (f := fun β => ‖X β x‖ ^ 2) (fun _ _ => by positivity) (Finset.mem_univ β))
    rcases eq_or_lt_of_le (Real.sqrt_nonneg (CRank_N X x)) with h | h
    · rw [← h, div_zero, zero_mul]; exact hM
    · rw [div_mul_eq_mul_div, div_le_iff₀ h]
      exact mul_le_mul_of_nonneg_left hX hM
  have := norm_sub_norm_le (CRank_co M X x β : ℂ) (((M / √(CRank_N X x) : ℝ) : ℂ) * (starRingEnd ℂ) (X β x))
  unfold CRank_co at this ⊢
  linarith

theorem CRank_prod_le {ι : Type} [Fintype ι] [DecidableEq ι] (z : ι → ℂ) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) {A B : ℝ} (hB : 0 ≤ B) (i0 : ι) (h0 : ‖z i0‖ ≤ A * u i0)
    (h : ∀ i, ‖z i‖ ≤ B * u i) :
    ‖∏ i, z i‖ ≤ A * B ^ (Fintype.card ι - 1) * ∏ i, u i := by
  rw [norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
    ← Finset.mul_prod_erase _ u (Finset.mem_univ i0)]
  have hrest : ∏ i ∈ Finset.univ.erase i0, ‖z i‖ ≤ ∏ i ∈ Finset.univ.erase i0, (B * u i) :=
    Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) (fun i _ => h i)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
    Finset.card_univ] at hrest
  have hA : 0 ≤ A * u i0 := (norm_nonneg _).trans h0
  calc ‖z i0‖ * ∏ i ∈ Finset.univ.erase i0, ‖z i‖
      ≤ (A * u i0) * (B ^ (Fintype.card ι - 1) * ∏ i ∈ Finset.univ.erase i0, u i) :=
        mul_le_mul h0 hrest (Finset.prod_nonneg fun _ _ => norm_nonneg _) hA
    _ = A * B ^ (Fintype.card ι - 1) * (u i0 * ∏ i ∈ Finset.univ.erase i0, u i) := by ring

theorem CRank_prod_ge {ι : Type} [Fintype ι] (z : ι → ℂ) (u : ι → ℝ)
    (hu : ∀ i, 0 ≤ u i) {A : ℝ} (hA : 0 ≤ A) (h : ∀ i, A * u i ≤ ‖z i‖) :
    A ^ Fintype.card ι * ∏ i, u i ≤ ‖∏ i, z i‖ := by
  rw [norm_prod, ← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod₀ (fun i _ => mul_nonneg hA (hu i)) (fun i _ => h i)

end MumfordTateTateForms
