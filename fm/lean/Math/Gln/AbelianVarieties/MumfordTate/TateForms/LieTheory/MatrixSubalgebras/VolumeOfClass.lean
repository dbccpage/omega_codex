import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.VolumeBound
import Gln.AbelianVarieties.MumfordTate.TateForms.LieTheory.MatrixSubalgebras.NormByCoordinates

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem volume_class {W : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hb : LinearIndependent ℝ b) (hW : (lin b : Set _) = stabL W) : ∃ ε δ₀ C : ℝ, 0 < ε ∧ 0 < δ₀ ∧
    0 < C ∧ ∀ (k : Mat ℝ (g + g)) (δ : ℝ) (G : Set (Fin d → ℝ)) (β : (Fin d → ℝ) → Mat ℝ (g + g)),
      IsSymplecticMatrix k → 0 < δ → δ ≤ δ₀ → (∀ y ∈ G, ‖y‖ ≤ δ ∧ IsSymplecticMatrix (β y)) →
      (∀ y ∈ G, ∀ y' ∈ G, β y * (β y')⁻¹ ∈ stabG W ∧
        nm (k * eb b y * β y * (k * eb b y' * β y')⁻¹ - 1) ≤ ε ∧
        (nm (β y * (β y')⁻¹ - 1) ≤ C * δ → β y = β y')) →
      MeasureTheory.volume G ≤ ENNReal.ofReal (C * Real.exp (-uu b k)) := by
  obtain ⟨δ₁, C₁, hδ₁, exists_opens_agree_mem⟩ := volume_piece hb hW
  obtain ⟨ε₁, hε₁, hlog⟩ := exists_log_stab ℝ g J
  obtain ⟨B, hBdef⟩ : ∃ B : ℝ, B = ∑ i, nm (b i) := ⟨_, rfl⟩
  have hB : 0 ≤ B := hBdef ▸ Finset.sum_nonneg fun i _ => matrixNorm_nonneg₅ _
  obtain ⟨L, hLdef⟩ : ∃ L : ℝ, L = (d : ℝ) * (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ)) + 1 :=
    ⟨_, rfl⟩
  have hL : 1 ≤ L := by
    have : (0 : ℝ) ≤ (d : ℝ) * (((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ)) := by positivity
    linarith
  obtain ⟨N1, hyp221⟩ : ∃ N1 : ℝ, N1 = ((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) + 1 := ⟨_, rfl⟩
  have hN1 : 1 ≤ N1 := by
    have : (0 : ℝ) ≤ ((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) := by positivity
    linarith
  obtain ⟨C₂, hC₂def⟩ : ∃ C₂ : ℝ, C₂ = max C₁ 0 := ⟨_, rfl⟩
  have hC₂ : 0 ≤ C₂ := hC₂def ▸ le_max_right _ _
  have hC0 : 0 ≤ (20 * L) ^ d * C₂ := mul_nonneg (pow_nonneg (by linarith) _) hC₂
  refine ⟨min ε₁ (1 / 4), min δ₁ (1 / (4 * (B + 1))), 1 + 6 * B + (20 * L) ^ d * C₂,
    lt_min hε₁ (by norm_num), lt_min hδ₁ (div_pos one_pos (by linarith)), by linarith, ?_⟩
  intro k δ G β hk hδ hδ₀ hG hpair
  rcases G.eq_empty_or_nonempty with rfl | ⟨ys, hys⟩
  · simp
  have hkU : IsUnit k := hk.isUnit
  have hkd : IsUnit k.det := (Matrix.isUnit_iff_isUnit_det k).1 hkU
  have hδ1 : δ ≤ δ₁ := hδ₀.trans (min_le_left _ _)
  have hδB : δ * (4 * (B + 1)) ≤ 1 := by
    have h := hδ₀.trans (min_le_right _ _)
    rwa [le_div_iff₀ (by linarith : (0 : ℝ) < 4 * (B + 1))] at h
  have hBδ : B * δ ≤ 1 / 4 := by nlinarith
  have hδq : δ ≤ 1 / 4 := by nlinarith
  have hXmem : ∀ y : Fin d → ℝ, (∑ i, y i • b i) ∈ stabL W := fun y => by
    rw [← hW]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have hXnm : ∀ y : Fin d → ℝ, nm (∑ i, y i • b i) ≤ B * ‖y‖ := fun y => by
    calc nm (∑ i, y i • b i) ≤ ∑ i, nm (y i • b i) := entryNorm_sum_le _
      _ ≤ ∑ i, ‖y‖ * nm (b i) := Finset.sum_le_sum fun i _ =>
          (nm_smul _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm y i) (matrixNorm_nonneg₅ _))
      _ = B * ‖y‖ := by rw [← Finset.mul_sum, hBdef, mul_comm]
  have hEmem : ∀ y, eb b y ∈ stabG W := fun y => exp_mem_stabiliser_of_mem_stabiliserLie (hXmem y)
  have hEinv : ∀ y, (eb b y)⁻¹ = NormedSpace.exp (-∑ i, y i • b i) := fun y => by
    rw [Matrix.exp_neg]; rfl
  have hEdet : ∀ y, IsUnit (eb b y).det := fun y =>
    (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp _)
  have hyB : ∀ y ∈ G, nm (∑ i, y i • b i) ≤ B * δ := fun y hy =>
    (hXnm y).trans (mul_le_mul_of_nonneg_left (hG y hy).1 hB)
  have hE1 : ∀ y ∈ G, nm (eb b y - 1) ≤ 2 * (B * δ) := fun y hy => by
    show nm (NormedSpace.exp (∑ i, y i • b i) - 1) ≤ _
    have h1 := hyB y hy
    exact (entryNorm_exp_sub_one_le (X := ∑ i, y i • b i) (by linarith)).trans (by linarith)
  have hEi1 : ∀ y ∈ G, nm ((eb b y)⁻¹ - 1) ≤ 2 * (B * δ) := fun y hy => by
    rw [hEinv]
    have h1 : nm (-∑ i, y i • b i) ≤ B * δ := by rw [entryNorm_neg_real]; exact hyB y hy
    exact (entryNorm_exp_sub_one_le (X := -∑ i, y i • b i) (by linarith)).trans (by linarith)
  have hnm1 : nm (1 : Mat ℝ (g + g)) ≤ ((g + g : ℕ) : ℝ) * ((g + g : ℕ) : ℝ) :=
    entryNorm_le_of_abs_entry_le_one fun i j => by rw [Matrix.one_apply]; split_ifs <;> simp
  have hNb : ∀ M : Mat ℝ (g + g), nm (M - 1) ≤ 1 → nm M ≤ N1 := fun M h => by
    calc nm M = nm ((M - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ nm (M - 1) + nm 1 := nm_add _ _
      _ ≤ N1 := by rw [hyp221]; linarith
  have hβU : ∀ y ∈ G, IsUnit (β y).det := fun y hy =>
    (Matrix.isUnit_iff_isUnit_det _).1 (hG y hy).2.isUnit
  have hPdet : ∀ y ∈ G, IsUnit (k * eb b y * β y).det := fun y hy => by
    rw [Matrix.det_mul, Matrix.det_mul]; exact (hkd.mul (hEdet y)).mul (hβU y hy)
  have hT : ∀ y ∈ G, eb b y * (β y * (β ys)⁻¹) * (eb b ys)⁻¹ ∈ stabG W := fun y hy =>
    mul_mem_stabilizerGroup (mul_mem_stabilizerGroup (hEmem y) (hpair y hy ys hys).1) (inv_mem_stabilizerGroup (hEmem ys))
  have hconj : ∀ y, k * (eb b y * (β y * (β ys)⁻¹) * (eb b ys)⁻¹) * k⁻¹ =
      k * eb b y * β y * (k * eb b ys * β ys)⁻¹ := fun y => by
    simp only [Matrix.mul_inv_rev, Matrix.mul_assoc]
  have hlogy : ∀ y ∈ G, ∃ Y ∈ stabL W,
      NormedSpace.exp Y = eb b y * (β y * (β ys)⁻¹) * (eb b ys)⁻¹ ∧
      nm (k * Y * k⁻¹) ≤ 2 * min ε₁ (1 / 4) := fun y hy => by
    have hc := (hpair y hy ys hys).2.1
    rw [← hconj y] at hc
    obtain ⟨Y, hY, hYe, hYn⟩ := hlog W k _ hk (hT y hy) (hc.trans (min_le_left _ _))
    exact ⟨Y, hY, hYe, hYn.trans (by linarith)⟩
  choose! Yf hYf using hlogy
  obtain ⟨e, A, he, -, -, hlin, -, -⟩ := exists_orth hb hkU
  have hent : ∀ i a c, |e i a c| ≤ 1 := fun i =>
    abs_entry_le_one_of_unit_matrix_norm (X := e i) (by simpa using he i i)
  have hZlin : ∀ y ∈ G, k * Yf y * k⁻¹ ∈ lin e := fun y hy => by
    refine (hlin _).2 ?_
    have h := (hYf y hy).1
    rw [← hW] at h
    exact h
  have hZnm : ∀ y ∈ G, nm (k * Yf y * k⁻¹) ≤ 1 / 2 := fun y hy =>
    (hYf y hy).2.2.trans (by have := min_le_right ε₁ (1 / 4); linarith)
  have hZexp : ∀ y ∈ G, NormedSpace.exp (k * Yf y * k⁻¹) =
      k * eb b y * β y * (k * eb b ys * β ys)⁻¹ := fun y hy => by
    rw [Matrix.exp_conj _ _ hkU, (hYf y hy).2.1, hconj y]
  have hcancel : ∀ X Y U : Mat ℝ (g + g), IsUnit U.det → X * U⁻¹ * (Y * U⁻¹)⁻¹ = X * Y⁻¹ := by
    intro X Y U hU
    rw [Matrix.mul_inv_rev, Matrix.nonsing_inv_nonsing_inv _ hU, Matrix.mul_assoc,
      ← Matrix.mul_assoc U⁻¹, Matrix.nonsing_inv_mul _ hU, Matrix.one_mul]
  obtain ⟨ζ₀, hζ₀, hpk⟩ := exists_opens_agree_mem k hk
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = nm k * nm k⁻¹ + 1 := ⟨_, rfl⟩
  have hK : 1 ≤ K := by
    have := mul_nonneg (matrixNorm_nonneg₅ k) (matrixNorm_nonneg₅ k⁻¹); rw [hKdef]; linarith
  have hNK : 0 < N1 ^ 2 * K := by positivity
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = min ζ₀ (δ / (N1 ^ 2 * K)) := ⟨_, rfl⟩
  have hη : 0 < η := by rw [hηdef]; exact lt_min hζ₀ (div_pos hδ hNK)
  have hηζ₀ : η ≤ ζ₀ := hηdef ▸ min_le_left _ _
  have hηδ : η * (N1 ^ 2 * K) ≤ δ := by
    have h : η ≤ δ / (N1 ^ 2 * K) := hηdef ▸ min_le_right _ _
    rwa [le_div_iff₀ hNK] at h
  have hNK1 : 1 ≤ N1 ^ 2 * K := by nlinarith
  have hηle : η ≤ δ := le_trans (le_mul_of_one_le_right hη.le hNK1) hηδ
  obtain ⟨ζ, hζdef⟩ : ∃ ζ : ℝ, ζ = η / (4 * L) := ⟨_, rfl⟩
  have hζ : 0 < ζ := by rw [hζdef]; exact div_pos hη (by linarith)
  have hζ1 : ζ ≤ 1 := by
    rw [hζdef]; exact (div_le_self hη.le (by linarith)).trans (by linarith)
  have h4Lζ : 4 * L * ζ = η := by rw [hζdef]; field_simp
  obtain ⟨cf, hcf⟩ : ∃ cf : (Fin d → ℝ) → Fin d → ℝ,
      ∀ y i, cf y i = ip (e i) (k * Yf y * k⁻¹) := ⟨_, fun _ _ => rfl⟩
  have hcf1 : ∀ y ∈ G, ∀ i, |cf y i| ≤ 1 := fun y hy i => by
    rw [hcf]; exact (abs_frobeniusInner_le_entryNorm (hent i)).trans ((hZnm y hy).trans (by norm_num))
  have hcell : ∀ y ∈ G, ∀ y' ∈ G, (∀ i, |cf y i - cf y' i| ≤ ζ) →
      nm (k * eb b y * β y * (k * eb b y' * β y')⁻¹ - 1) ≤ η := by
    intro y hy y' hy' hd
    have hZZ : nm (k * Yf y * k⁻¹ - k * Yf y' * k⁻¹) ≤ L * ζ := by
      have h := entryNorm_le_of_coordinates_le he (sub_mem (hZlin y hy) (hZlin y' hy')) (t := ζ)
        (fun i => by rw [frobeniusInner_sub, ← hcf, ← hcf]; exact hd i)
      rw [hLdef]; nlinarith
    have hex := entryNorm_exp_sub_exp_sub_le (hZnm y hy) (hZnm y' hy') (by norm_num : (1 / 2 : ℝ) ≤ 1)
    have hD : nm (NormedSpace.exp (k * Yf y * k⁻¹) - NormedSpace.exp (k * Yf y' * k⁻¹)) ≤
        2 * nm (k * Yf y * k⁻¹ - k * Yf y' * k⁻¹) := by
      calc _ = nm ((NormedSpace.exp (k * Yf y * k⁻¹) - NormedSpace.exp (k * Yf y' * k⁻¹) -
            (k * Yf y * k⁻¹ - k * Yf y' * k⁻¹)) + (k * Yf y * k⁻¹ - k * Yf y' * k⁻¹)) := by
            rw [sub_add_cancel]
        _ ≤ _ := nm_add _ _
        _ ≤ _ := by linarith
    have hW1 : nm (NormedSpace.exp (-(k * Yf y' * k⁻¹)) - 1) ≤ 1 := by
      have h1 : nm (-(k * Yf y' * k⁻¹)) ≤ 1 / 2 := by rw [entryNorm_neg_real]; exact hZnm y' hy'
      exact (entryNorm_exp_sub_one_le (by linarith)).trans (by linarith)
    have hone : NormedSpace.exp (k * Yf y' * k⁻¹) * NormedSpace.exp (-(k * Yf y' * k⁻¹)) = 1 := by
      have hu : IsUnit (NormedSpace.exp (k * Yf y' * k⁻¹)).det :=
        (Matrix.isUnit_iff_isUnit_det _).1 (Matrix.isUnit_exp (k * Yf y' * k⁻¹))
      rw [Matrix.exp_neg, Matrix.mul_nonsing_inv _ hu]
    have hQ : k * eb b y * β y * (k * eb b y' * β y')⁻¹ =
        NormedSpace.exp (k * Yf y * k⁻¹) * NormedSpace.exp (-(k * Yf y' * k⁻¹)) := by
      rw [Matrix.exp_neg, hZexp y hy, hZexp y' hy', hcancel _ _ _ (hPdet ys hys)]
    have hid : NormedSpace.exp (k * Yf y * k⁻¹) * NormedSpace.exp (-(k * Yf y' * k⁻¹)) - 1 =
        (NormedSpace.exp (k * Yf y * k⁻¹) - NormedSpace.exp (k * Yf y' * k⁻¹)) *
          (NormedSpace.exp (-(k * Yf y' * k⁻¹)) - 1) +
        (NormedSpace.exp (k * Yf y * k⁻¹) - NormedSpace.exp (k * Yf y' * k⁻¹)) +
        (NormedSpace.exp (k * Yf y' * k⁻¹) * NormedSpace.exp (-(k * Yf y' * k⁻¹)) - 1) := by
      noncomm_ring
    rw [hone, sub_self, add_zero] at hid
    rw [hQ, hid]
    have hm := matrixNorm_mul_le₄ (NormedSpace.exp (k * Yf y * k⁻¹) - NormedSpace.exp (k * Yf y' * k⁻¹))
      (NormedSpace.exp (-(k * Yf y' * k⁻¹)) - 1)
    have hm2 := mul_le_mul_of_nonneg_left hW1
      (matrixNorm_nonneg₅ (NormedSpace.exp (k * Yf y * k⁻¹) - NormedSpace.exp (k * Yf y' * k⁻¹)))
    calc _ ≤ _ := nm_add _ _
      _ ≤ η := by nlinarith
  have hβeq : ∀ y ∈ G, ∀ y' ∈ G, nm (k * eb b y * β y * (k * eb b y' * β y')⁻¹ - 1) ≤ η →
      β y = β y' := by
    intro y hy y' hy' hq
    refine (hpair y hy y' hy').2.2 ?_
    set Qm := k * eb b y * β y * (k * eb b y' * β y')⁻¹ with hQm
    have h1 : (eb b y)⁻¹ * (k⁻¹ * Qm * k) * eb b y' = β y * (β y')⁻¹ := by
      rw [hQm, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
      simp only [Matrix.mul_assoc]
      rw [Matrix.nonsing_inv_mul_cancel_left k _ hkd, Matrix.nonsing_inv_mul_cancel_left k _ hkd,
        Matrix.nonsing_inv_mul_cancel_left (eb b y) _ (hEdet y),
        Matrix.nonsing_inv_mul _ (hEdet y'), Matrix.mul_one]
    have h2 : k⁻¹ * k = 1 := Matrix.nonsing_inv_mul k hkd
    have h3 : (eb b y)⁻¹ * (k⁻¹ * (Qm - 1) * k) * eb b y' + ((eb b y)⁻¹ * eb b y' - 1) =
        (eb b y)⁻¹ * (k⁻¹ * Qm * k) * eb b y' - (eb b y)⁻¹ * (k⁻¹ * k) * eb b y' +
          ((eb b y)⁻¹ * eb b y' - 1) := by noncomm_ring
    rw [h2, Matrix.mul_one, h1] at h3
    have hkey : β y * (β y')⁻¹ - 1 =
        (eb b y)⁻¹ * (k⁻¹ * (Qm - 1) * k) * eb b y' + ((eb b y)⁻¹ * eb b y' - 1) := by
      rw [h3]; abel
    have hEiN : nm (eb b y)⁻¹ ≤ N1 := hNb _ ((hEi1 y hy).trans (by linarith))
    have hEN : nm (eb b y') ≤ N1 := hNb _ ((hE1 y' hy').trans (by linarith))
    have a1 : nm (k⁻¹ * (Qm - 1) * k) ≤ K * η := by
      calc nm (k⁻¹ * (Qm - 1) * k) ≤ nm (k⁻¹ * (Qm - 1)) * nm k := matrixNorm_mul_le₄ _ _
        _ ≤ nm k⁻¹ * nm (Qm - 1) * nm k :=
          mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _)
        _ ≤ nm k⁻¹ * η * nm k :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (matrixNorm_nonneg₅ _)) (matrixNorm_nonneg₅ _)
        _ ≤ K * η := by
          rw [hKdef]; nlinarith [matrixNorm_nonneg₅ k, matrixNorm_nonneg₅ k⁻¹]
    have a2 : nm ((eb b y)⁻¹ * (k⁻¹ * (Qm - 1) * k) * eb b y') ≤ N1 * (K * η) * N1 := by
      calc _ ≤ nm ((eb b y)⁻¹ * (k⁻¹ * (Qm - 1) * k)) * nm (eb b y') := matrixNorm_mul_le₄ _ _
        _ ≤ (nm (eb b y)⁻¹ * nm (k⁻¹ * (Qm - 1) * k)) * nm (eb b y') :=
          mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) (matrixNorm_nonneg₅ _)
        _ ≤ (N1 * (K * η)) * N1 :=
          mul_le_mul (mul_le_mul hEiN a1 (matrixNorm_nonneg₅ _) (by linarith)) hEN (matrixNorm_nonneg₅ _)
            (by positivity)
    have hii : (eb b y)⁻¹ * eb b y' - 1 =
        ((eb b y)⁻¹ - 1) * (eb b y' - 1) + ((eb b y)⁻¹ - 1) + (eb b y' - 1) := by noncomm_ring
    have a3 : nm ((eb b y)⁻¹ * eb b y' - 1) ≤ 6 * B * δ := by
      rw [hii]
      have u1 := hEi1 y hy
      have u2 := hE1 y' hy'
      have u3 := matrixNorm_mul_le₄ ((eb b y)⁻¹ - 1) (eb b y' - 1)
      have u4 := nm_add (((eb b y)⁻¹ - 1) * (eb b y' - 1) + ((eb b y)⁻¹ - 1)) (eb b y' - 1)
      have u5 := nm_add (((eb b y)⁻¹ - 1) * (eb b y' - 1)) ((eb b y)⁻¹ - 1)
      have u6 := mul_le_mul u1 u2 (matrixNorm_nonneg₅ _) (by positivity)
      have hBδ0 : 0 ≤ B * δ := mul_nonneg hB hδ.le
      have u7 : 2 * (B * δ) * (2 * (B * δ)) ≤ B * δ := by
        calc 2 * (B * δ) * (2 * (B * δ)) = (B * δ) * (4 * (B * δ)) := by ring
          _ ≤ (B * δ) * 1 := mul_le_mul_of_nonneg_left (by linarith) hBδ0
          _ = B * δ := mul_one _
      linarith
    rw [hkey]
    have a4 := nm_add ((eb b y)⁻¹ * (k⁻¹ * (Qm - 1) * k) * eb b y') ((eb b y)⁻¹ * eb b y' - 1)
    have a5 : N1 * (K * η) * N1 = η * (N1 ^ 2 * K) := by ring
    have a6 := mul_nonneg hC0 hδ.le
    linarith
  have hsame : ∀ y y', β y = β y' → IsUnit (β y').det →
      k * eb b y * β y * (k * eb b y' * β y')⁻¹ = k * (eb b y * (eb b y')⁻¹) * k⁻¹ := by
    intro y y' h hd
    rw [h, Matrix.mul_inv_rev, Matrix.mul_inv_rev]
    simp only [Matrix.mul_assoc]
    rw [Matrix.mul_nonsing_inv_cancel_left _ _ hd]
  obtain ⟨N, hNdef⟩ : ∃ N : ℤ, N = ⌈1 / ζ⌉ := ⟨_, rfl⟩
  have hN0 : 0 ≤ N := by rw [hNdef]; exact Int.ceil_nonneg (by positivity)
  have hNge : 1 / ζ ≤ (N : ℝ) := by rw [hNdef]; exact Int.le_ceil _
  have hNlt : (N : ℝ) < 1 / ζ + 1 := by rw [hNdef]; exact Int.ceil_lt_add_one _
  let S : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-N) N
  have hmemS : ∀ y ∈ G, (fun i => ⌊cf y i / ζ⌋) ∈ S := by
    intro y hy
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have hc := abs_le.1 (hcf1 y hy i)
    have hdl : -(1 / ζ) ≤ cf y i / ζ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hc.1 (inv_nonneg.2 hζ.le)
    have hdu : cf y i / ζ ≤ 1 / ζ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_right hc.2 (inv_nonneg.2 hζ.le)
    constructor
    · rw [Int.le_floor]; push_cast; linarith
    · have h := (Int.floor_le (cf y i / ζ)).trans (hdu.trans hNge)
      exact_mod_cast h
  have hpc : ∀ m, MeasureTheory.volume {y | y ∈ G ∧ (fun i => ⌊cf y i / ζ⌋) = m} ≤
      ENNReal.ofReal (C₂ * η ^ d * Real.exp (-uu b k)) := by
    intro m
    by_cases h : ∃ y₀, y₀ ∈ G ∧ (fun i => ⌊cf y₀ i / ζ⌋) = m
    · obtain ⟨y₀, hy₀, rfl⟩ := h
      calc _ ≤ MeasureTheory.volume {y : Fin d → ℝ | ‖y‖ ≤ δ₁ ∧
            nm (k * (eb b y * (eb b y₀)⁻¹) * k⁻¹ - 1) ≤ η} := by
            refine MeasureTheory.measure_mono ?_
            rintro y ⟨hy, hym⟩
            refine ⟨(hG y hy).1.trans hδ1, ?_⟩
            have hd : ∀ i, |cf y i - cf y₀ i| ≤ ζ := fun i => by
              have hfl : ⌊cf y i / ζ⌋ = ⌊cf y₀ i / ζ⌋ := congrFun hym i
              have h1 := Int.abs_sub_lt_one_of_floor_eq_floor hfl
              rw [← sub_div, abs_div, abs_of_pos hζ, div_lt_one hζ] at h1
              exact h1.le
            have hq := hcell y hy y₀ hy₀ hd
            rw [← hsame y y₀ (hβeq y hy y₀ hy₀ hq) (hβU y₀ hy₀)]
            exact hq
        _ ≤ ENNReal.ofReal (C₁ * η ^ d * Real.exp (-uu b k)) :=
            hpk η y₀ hη hηζ₀ ((hG y₀ hy₀).1.trans hδ1)
        _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hC₂def ▸ le_max_left _ _) (pow_nonneg hη.le _))
            (Real.exp_pos _).le)
    · have he0 : {y | y ∈ G ∧ (fun i => ⌊cf y i / ζ⌋) = m} = ∅ := by
        ext y
        simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        exact fun h' => h ⟨y, h'⟩
      rw [he0, MeasureTheory.measure_empty]
      exact bot_le
  have hcard : (S.card : ℝ) ≤ (5 / ζ) ^ d := by
    have hc : (S.card : ℝ) = ((N : ℝ) + 1 + N) ^ d := by
      have h1 : S.card = ((Finset.Icc (-N) N).card) ^ d := by
        simp only [S, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      have h2 : (((Finset.Icc (-N) N).card : ℕ) : ℝ) = (N : ℝ) + 1 + N := by
        rw [Int.card_Icc]
        have h3 : (((N + 1 - -N).toNat : ℕ) : ℤ) = N + 1 - -N := Int.toNat_of_nonneg (by omega)
        have h4 : (((N + 1 - -N).toNat : ℕ) : ℝ) = ((((N + 1 - -N).toNat : ℕ) : ℤ) : ℝ) :=
          (Int.cast_natCast _).symm
        rw [h4, h3]; push_cast; ring
      rw [h1, Nat.cast_pow, h2]
    rw [hc]
    have hu : 1 ≤ 1 / ζ := one_le_one_div hζ hζ1
    have h5 : (5 : ℝ) / ζ = 5 * (1 / ζ) := by ring
    have hN0' : (0 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN0
    have hpos : (0 : ℝ) ≤ (N : ℝ) + 1 + N := add_nonneg (add_nonneg hN0' zero_le_one) hN0'
    rw [h5]
    exact pow_le_pow_left₀ hpos (two_mul_add_one_le_five_mul _ _ hNlt hu) d
  have h20 : 5 / ζ * η = 20 * L := by rw [hζdef]; field_simp; ring
  have hX := Real.exp_pos (-uu b k)
  have hfin : (S.card : ℝ) * (C₂ * η ^ d * Real.exp (-uu b k)) ≤
      (1 + 6 * B + (20 * L) ^ d * C₂) * Real.exp (-uu b k) := by
    calc (S.card : ℝ) * (C₂ * η ^ d * Real.exp (-uu b k))
        ≤ (5 / ζ) ^ d * (C₂ * η ^ d * Real.exp (-uu b k)) :=
          mul_le_mul_of_nonneg_right hcard
            (mul_nonneg (mul_nonneg hC₂ (pow_nonneg hη.le _)) hX.le)
      _ = (5 / ζ * η) ^ d * C₂ * Real.exp (-uu b k) := by rw [mul_pow]; ring
      _ = (20 * L) ^ d * C₂ * Real.exp (-uu b k) := by rw [h20]
      _ ≤ _ := by
          have a7 := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 + 6 * B) hX.le
          linarith
  have hcover : G ⊆ ⋃ m ∈ S, {y | y ∈ G ∧ (fun i => ⌊cf y i / ζ⌋) = m} := fun y hy =>
    Set.mem_biUnion (hmemS y hy) ⟨hy, rfl⟩
  calc MeasureTheory.volume G
      ≤ MeasureTheory.volume (⋃ m ∈ S, {y | y ∈ G ∧ (fun i => ⌊cf y i / ζ⌋) = m}) :=
        MeasureTheory.measure_mono hcover
    _ ≤ ∑ m ∈ S, MeasureTheory.volume {y | y ∈ G ∧ (fun i => ⌊cf y i / ζ⌋) = m} :=
        MeasureTheory.measure_biUnion_finset_le _ _
    _ ≤ ∑ m ∈ S, ENNReal.ofReal (C₂ * η ^ d * Real.exp (-uu b k)) :=
        Finset.sum_le_sum fun m _ => hpc m
    _ = ENNReal.ofReal (S.card * (C₂ * η ^ d * Real.exp (-uu b k))) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
    _ ≤ _ := ENNReal.ofReal_le_ofReal hfin

end MumfordTateTateForms
