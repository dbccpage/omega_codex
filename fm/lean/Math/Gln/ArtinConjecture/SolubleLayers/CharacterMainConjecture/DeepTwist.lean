import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Hadamard

namespace ArtinSoluble.C.DeepTwist
open Finset Filter Topology Hadamard

variable {K : Type} [NormedField K] [IsUltrametricDist K]
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H H' : ℕ → Type}

def Upper (e : ∀ n, ι → H n → K) : Prop := ∀ M > 1, ∀ᶠ n in atTop, ∀ σ h, ‖e n σ h‖ ≤ M

def Lower (e : ∀ n, ι → H n → K) : Prop :=
  ∀ c < 1, ∀ᶠ n in atTop, ∃ h : ι → H n, c ≤ ‖(Matrix.of fun σ j => e n σ (h j)).det‖

noncomputable def wedgeNorm {H : Type} (e : ι → H → K) : ℝ := ⨆ h : ι → H, ‖(Matrix.of fun σ j => e σ (h j)).det‖

theorem exists_slack (m : ℕ) {a b : ℝ} (h : a < b) : ∃ M > 1, a * M ^ m < b := by
  have : ∀ᶠ M in 𝓝 (1 : ℝ), a * M ^ m < b :=
    ContinuousAt.eventually_lt (by fun_prop) continuousAt_const (by simpa)
  exact this.exists_gt

theorem tendsto_wedgeNorm {e : ∀ n, ι → H n → K} (hu : Upper e) (hl : Lower e) :
    Tendsto (fun n => wedgeNorm (e n)) atTop (𝓝 1) := by
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · obtain ⟨c, hac, hc⟩ := exists_between ha
    filter_upwards [hl c hc, hu 2 one_lt_two] with n ⟨h, hh⟩ hn
    refine hac.trans_le (le_ciSup_of_le ⟨∏ _i : ι, 2, ?_⟩ h hh)
    rintro _ ⟨h, rfl⟩
    exact norm_det_le _ _ fun _ _ => hn _ _
  · obtain ⟨M, hM, h⟩ := exists_slack (Fintype.card ι) ha
    filter_upwards [hu M hM] with n hn
    refine lt_of_le_of_lt (Real.iSup_le (fun h => ?_) (by positivity)) h
    exact (norm_det_le _ (fun _ => M) fun _ _ => hn _ _).trans (by simp)

theorem Lower.subset {e : ∀ n, ι → H n → K} (hl : Lower e) (hu : Upper e) (I : Finset ι) :
    Lower fun n (σ : I) => e n σ := by
  intro c hc
  obtain ⟨M, hM, h⟩ := exists_slack (Fintype.card ι) hc
  filter_upwards [hl _ h, hu M hM] with n ⟨h, hh⟩ hn
  obtain ⟨j, hj⟩ := exists_minor (Matrix.of fun σ j => e n σ (h j)) I hM.le fun _ _ => hn _ _
  rw [mul_comm] at hh
  exact ⟨h ∘ j, le_of_mul_le_mul_left (hh.trans hj) (by positivity)⟩

theorem Lower.perturb {e : ∀ n, ι → H n → K} {e' : ∀ n, ι → H' n → K} (hl : Lower e') (hu : Upper e)
    (a : ℕ → K) (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 1))
    (lift : ∀ᶠ n in atTop, ∀ h', ∃ h, ∀ σ, ‖a n * e' n σ h' - e n σ h‖ ≤ 1 / 2) : Lower e := by
  intro c hc
  obtain ⟨M, hM, hM'⟩ := exists_slack (Fintype.card ι) (a := 1 / 2) (b := 3 / 4) (by norm_num)
  obtain ⟨d, hd, hd1⟩ := exists_between (max_lt hc (by norm_num : (3 / 4 : ℝ) < 1))
  have := ((ha.pow (Fintype.card ι)).mul_const d).eventually_const_lt (u := max c (3 / 4)) (by simpa using hd)
  filter_upwards [hl d hd1, hu M hM, lift, this] with n ⟨h', hh⟩ hn hf hb
  choose f hf using hf
  refine ⟨f ∘ h', ?_⟩
  set A := a n • Matrix.of fun σ j => e' n σ (h' j) with hA
  set B := Matrix.of fun σ j => e n σ ((f ∘ h') j)
  have tri : ∀ x y : K, ‖x‖ ≤ max ‖y‖ ‖x - y‖ := fun x y => by
    simpa using IsUltrametricDist.norm_add_le_max y (x - y)
  have h1 := norm_det_sub_le A B hM.le (d := 1 / 2) (by norm_num)
    (fun i j => (tri _ (B i j)).trans (max_le (hn _ _) ((hf _ _).trans (by linarith))))
    (fun _ _ => hn _ _) fun _ _ => hf _ _
  have h2 : max c (3 / 4) < ‖A.det‖ := hb.trans_le (by rw [hA, Matrix.det_smul, norm_mul, norm_pow]; gcongr)
  by_contra! h
  exact (tri A.det B.det).not_gt (lt_of_le_of_lt (max_le_max h.le (by linarith)) h2)

def pw (s : K) (n : ℕ) (k : ℤ) : K := (s ^ n) ^ (1 - 2 * k)

def fac (K : Type) [NormedField K] (k : ℤ) : K := k.toNat.factorial

def B (s : K) (n : ℕ) (k : ℤ) : K := pw s n k / fac K (k - 1)

def scaled (s : K) (k : ι → ℤ) (e : ∀ n, ι → H n → K) (n : ℕ) (σ : ι) (h : H n) : K := (B s n (k σ))⁻¹ * e n σ h

omit [IsUltrametricDist K] in
theorem wedgeNorm_scaled (s : K) (k : ι → ℤ) (e : ∀ n, ι → H n → K) (n : ℕ) :
    wedgeNorm (scaled s k e n) = wedgeNorm (e n) / ∏ σ, ‖B s n (k σ)‖ := by
  rw [wedgeNorm, wedgeNorm, div_eq_inv_mul, Real.mul_iSup_of_nonneg (by positivity)]
  refine iSup_congr fun h => ?_
  refine (congrArg norm (Matrix.det_mul_column (fun σ => (B s n (k σ))⁻¹) (Matrix.of fun σ j => e n σ (h j)))).trans ?_
  simp

variable [CharZero K]

omit [IsUltrametricDist K] in
theorem fac_ne (k : ℤ) : fac K k ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)

theorem tendsto_wedgeNorm_div_prod_norm [∀ n, Nonempty (H' n)] {s : K} (hs : s ≠ 0) (k : ι → ℤ) (I : Finset ι)
    (e : ∀ n, I → H n → K) (e' : ∀ n, ι → H' n → K) (γ a : ℕ → K) (d : ℕ → ℝ)
    (C11_3a : Upper (scaled s (fun σ : I => k σ) e)) (C11_3a' : Upper (scaled s k e'))
    (C11_3b : ∀ᶠ n in atTop, ∀ h', ∃ h, ∀ σ : I, ‖a n * e' n σ h' - e n σ h‖ ≤ ‖B s n (k σ)‖ / 2)
    (C11_4 : ∀ᶠ n in atTop, ‖γ n‖ = ∏ σ, ‖pw s n (k σ)‖)
    (C10_4 : ∀ᶠ n in atTop, wedgeNorm (e' n) = ‖γ n / ∏ σ, fac K (k σ - 1)‖ * d n)
    (ha : Tendsto (fun n => ‖a n‖) atTop (𝓝 1)) (hd : Tendsto d atTop (𝓝 1)) :
    Tendsto (fun n => wedgeNorm (e n) / ∏ σ : I, ‖B s n (k σ)‖) atTop (𝓝 1) := by
  have hB : ∀ n k, 0 < ‖B s n k‖ := fun n k =>
    norm_pos_iff.2 (div_ne_zero (zpow_ne_zero _ (pow_ne_zero _ hs)) (fac_ne _))
  have hl : Lower (scaled s k e') := by
    intro c hc
    filter_upwards [C11_4, C10_4, hd.eventually_const_lt hc] with n h1 h2 h3
    have e1 : ‖γ n / ∏ σ, fac K (k σ - 1)‖ = ∏ σ, ‖B s n (k σ)‖ := by simp [B, h1]
    have : c < wedgeNorm (scaled s k e' n) := by
      rwa [wedgeNorm_scaled, h2, e1, mul_div_cancel_left₀ _ (prod_pos fun _ _ => hB _ _).ne']
    obtain ⟨h, hh⟩ := exists_lt_of_lt_ciSup this
    exact ⟨h, hh.le⟩
  simp only [← wedgeNorm_scaled s (fun σ : I => k σ) e]
  refine tendsto_wedgeNorm C11_3a ((hl.subset C11_3a' I).perturb C11_3a a ha ?_)
  filter_upwards [C11_3b] with n hn h'
  obtain ⟨h, hh⟩ := hn h'
  refine ⟨h, fun σ => ?_⟩
  simp only [scaled]
  rw [mul_left_comm, ← mul_sub, norm_mul, norm_inv, inv_mul_le_iff₀ (hB _ _)]
  linarith [hh σ]

def gammaStar (Φ Sg : Finset ι) (k : ι → ℤ) (γ : K) : K :=
  γ⁻¹ * (∏ σ ∈ Φ ∩ Sg, fac K (k σ - 1)) / ∏ σ ∈ Sg \ Φ, fac K (-k σ)

def flipFac (K : Type) [NormedField K] (Φ Sg : Finset ι) (k : ι → ℤ) : K :=
  (∏ σ ∈ Sg \ Φ, fac K (-k σ)) * ∏ σ ∈ Φ \ Sg, fac K (k σ - 1)

omit [IsUltrametricDist K] [Fintype ι] in
theorem flipFac_mul (Φ Sg : Finset ι) (k : ι → ℤ) (γ L : K) :
    flipFac K Φ Sg k * (gammaStar Φ Sg k γ * L) = (∏ σ ∈ Φ, fac K (k σ - 1)) * γ⁻¹ * L := by
  have : ∏ σ ∈ Sg \ Φ, fac K (-k σ) ≠ 0 := prod_ne_zero_iff.2 fun _ _ => fac_ne _
  rw [← prod_inter_mul_prod_sdiff Φ Sg, flipFac, gammaStar]
  field_simp

omit [IsUltrametricDist K] [Fintype ι] in
theorem C0_3_count {s : K} (hs : s ≠ 0) (Φ Sg : Finset ι) (hcard : Φ.card = Sg.card) (k : ι → ℤ)
    (C : K) (γ c r w : ℕ → K)
    (C10_3 : ∀ᶠ n in atTop, ‖c n‖ = ‖C‖)
    (C10_2b : ∀ᶠ n in atTop, ‖gammaStar Φ Sg k (γ n)‖ = ‖C * r n‖)
    (C11_4 : ∀ᶠ n in atTop, ‖γ n‖ = ∏ σ ∈ Sg, ‖pw s n (k σ)‖)
    (tendsto_wedgeNorm_div_prod_norm : Tendsto (fun n => ‖w n‖ / ∏ σ ∈ Φ, ‖B s n (k σ)‖) atTop (𝓝 1)) :
    Tendsto (fun n : ℕ => ‖(s ^ 2) ^ (n * (∑ σ ∈ Φ \ Sg, k σ - ∑ σ ∈ Sg \ Φ, k σ)) *
      (flipFac K Φ Sg k * (c n * r n * w n))‖) atTop (𝓝 1) := by
  refine tendsto_wedgeNorm_div_prod_norm.congr' ?_
  filter_upwards [C10_3, C10_2b, C11_4] with n h1 h2 h3
  have hn : s ^ n ≠ 0 := pow_ne_zero _ hs
  have pr : ∀ A : Finset ι, ∏ σ ∈ A, pw s n (k σ) = (s ^ n) ^ ∑ σ ∈ A, (1 - 2 * k σ) := fun A => by
    induction A using Finset.induction_on with
    | empty => simp
    | insert j A hj ih => rw [prod_insert hj, sum_insert hj, ih, zpow_add₀ hn, pw]
  have e : (s ^ 2) ^ (n * (∑ σ ∈ Φ \ Sg, k σ - ∑ σ ∈ Sg \ Φ, k σ)) =
      (∏ σ ∈ Sg, pw s n (k σ)) / ∏ σ ∈ Φ, pw s n (k σ) := by
    rw [pr, pr, ← zpow_sub₀ hn, sum_sdiff_sub_sum_sdiff, ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul]
    congr 1
    simp [← mul_sum, hcard]; ring
  have e2 : ‖flipFac K Φ Sg k * (c n * r n * w n)‖ = ‖flipFac K Φ Sg k * (gammaStar Φ Sg k (γ n) * w n)‖ := by
    simp [h1, h2]
  rw [norm_mul, e2, flipFac_mul, e]
  have : ∏ σ ∈ Sg, ‖pw s n (k σ)‖ ≠ 0 := prod_ne_zero_iff.2 fun _ _ => norm_ne_zero_iff.2 (zpow_ne_zero _ hn)
  simp only [B, norm_mul, norm_div, norm_inv, norm_prod, h3, prod_div_distrib]
  field_simp

end ArtinSoluble.C.DeepTwist
