import Gln.AbelianVarieties.MumfordTate.TateForms.RealGroups.StabilizerOrbits.RationalPointCount

open Complex Matrix
open scoped NumberField

namespace MumfordTateTateForms

variable {g n : ℕ}

variable {J : Type} [Fintype J] [DecidableEq J] {d : ℕ}

theorem floor_div_mem_Icc_of_abs_le {x B η : ℝ} (hη : 0 < η) (hx : |x| ≤ B) :
    ⌊x / η⌋ ∈ Finset.Icc (-(⌈B / η⌉ + 1)) (⌈B / η⌉ + 1) := by
  have h1 : |x / η| ≤ B / η := by
    rw [abs_div, abs_of_pos hη]; exact div_le_div_of_nonneg_right hx hη.le
  have h2 := Int.le_ceil (B / η)
  rw [Finset.mem_Icc]; constructor
  · rw [Int.le_floor]; push_cast; linarith [neg_abs_le (x / η)]
  · have h3 := Int.floor_le (x / η)
    have : (⌊x / η⌋ : ℝ) ≤ ((⌈B / η⌉ + 1 : ℤ) : ℝ) := by
      push_cast; linarith [le_abs_self (x / η)]
    exact_mod_cast this

theorem two_pow_mul_le_exp_add (K : ℝ) (m : ℕ) : (2 : ℝ) ^ m * K ≤ Real.exp (m + K) := by
  have h2 : (2 : ℝ) ^ m ≤ Real.exp m := by
    have : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    calc (2 : ℝ) ^ m ≤ (Real.exp 1) ^ m := pow_le_pow_left₀ (by norm_num) this m
      _ = Real.exp m := by rw [← Real.exp_nat_mul, mul_one]
  have hK : K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  calc (2 : ℝ) ^ m * K ≤ (2 : ℝ) ^ m * Real.exp K := mul_le_mul_of_nonneg_left hK (by positivity)
    _ ≤ Real.exp m * Real.exp K := mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = Real.exp (m + K) := (Real.exp_add _ _).symm

theorem exists_chart_mem_stabilizer_near_one {L : Submodule ℝ (Ten ℝ J (g + g))} {b : Fin d → Mat ℝ (g + g)}
    (hW : (lin b : Set _) = stabL L) {k₀ : Mat ℝ (g + g)} (hk : IsSymplecticMatrix k₀) {r : ℝ} (hr : 0 < r) :
    ∃ δ₁ E₁ : ℝ, 0 < δ₁ ∧ 0 ≤ E₁ ∧ ∀ y : Fin d → ℝ, ‖y‖ ≤ δ₁ → eb b y ∈ stabG L ∧
      nm (k₀ * eb b y * k₀⁻¹ - 1) ≤ r ∧ nm (eb b y) ≤ E₁ := by
  set B₀ := ∑ i, nm (b i)
  set K := nm k₀
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun i _ => matrixNorm_nonneg₅ _
  have hK : 0 ≤ K := matrixNorm_nonneg₅ _
  set ρ := min 1 (r / (2 * K * K + 1))
  have hρ : 0 < ρ := lt_min one_pos (by positivity)
  have hn1 := matrixNorm_nonneg₅ (1 : Mat ℝ (g + g))
  refine ⟨ρ / (B₀ + 1), 2 + nm (1 : Mat ℝ (g + g)), by positivity, by linarith, fun y hy => ?_⟩
  set X := ∑ i, y i • b i with hXdef
  have hX : nm X ≤ ρ := by
    calc nm X ≤ ∑ i, nm (y i • b i) := matrixNorm_finset_sum_le _ _
      _ ≤ ∑ i, ‖y‖ * nm (b i) := Finset.sum_le_sum fun i _ =>
          (nm_smul _ _).trans (mul_le_mul_of_nonneg_right (norm_le_pi_norm y i) (matrixNorm_nonneg₅ _))
      _ = ‖y‖ * B₀ := by rw [Finset.mul_sum]
      _ ≤ ρ / (B₀ + 1) * B₀ := mul_le_mul_of_nonneg_right hy hB₀
      _ ≤ ρ := by
          rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
  have hX1 : nm X ≤ 1 := hX.trans (min_le_left _ _)
  have hE : nm (eb b y - 1) ≤ 2 * nm X := entryNorm_exp_sub_one_le hX1
  have hXL : X ∈ stabL L := by
    rw [← hW]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨exp_mem_stabiliser_of_mem_stabiliserLie hXL, ?_, ?_⟩
  · have hinv : k₀ * k₀⁻¹ = 1 := symplectic_matrix_mul_inv_cancel hk
    have e1 : k₀ * eb b y * k₀⁻¹ - 1 = k₀ * (eb b y - 1) * k₀⁻¹ := by
      rw [mul_sub, sub_mul, mul_one, hinv]
    rw [e1]
    have h1 : nm (k₀ * (eb b y - 1) * k₀⁻¹) ≤ K * (2 * ρ) * K := by
      calc _ ≤ nm (k₀ * (eb b y - 1)) * nm k₀⁻¹ := matrixNorm_mul_le₄ _ _
        _ ≤ (K * nm (eb b y - 1)) * K := by
            rw [hk.matrixNorm_inv_of_isSymplectic]; exact mul_le_mul_of_nonneg_right (matrixNorm_mul_le₄ _ _) hK
        _ ≤ K * (2 * ρ) * K := by
            apply mul_le_mul_of_nonneg_right _ hK
            apply mul_le_mul_of_nonneg_left _ hK
            linarith
    have h2 : ρ * (2 * K * K + 1) ≤ r := by
      have := min_le_right 1 (r / (2 * K * K + 1))
      rwa [le_div_iff₀ (by positivity)] at this
    nlinarith
  · calc nm (eb b y) = nm ((eb b y - 1) + 1) := by rw [sub_add_cancel]
      _ ≤ nm (eb b y - 1) + nm (1 : Mat ℝ (g + g)) := nm_add _ _
      _ ≤ 2 + nm (1 : Mat ℝ (g + g)) := by linarith

theorem rational_point_count_exp_inequality {Cv cw Cw Nf u : ℝ} {C₁ m : ℕ} (d : ℕ) (hCv : 0 < Cv) (hcw : 0 < cw)
    (hNf : 0 ≤ Nf) (hm : (1 : ℝ) ≤ m) (hu : cw * m - Cw ≤ u)
    (h0 : 16 * Nf * Cv * Real.exp Cw * (2 * (Cv + 1)) ^ d *
      (m : ℝ) ^ (2 * C₁ + (4 * C₁ + 1) * d) * Real.exp (-(cw / 2 * m)) ≤ 1 / 2) :
    ((m ^ (2 * C₁) + 1 : ℕ) : ℝ) * (⌈Real.exp (cw / 2 * m)⌉₊ : ℝ) * Nf * (Cv * Real.exp (-u)) <
      (1 / (2 * (Cv + 1) * (m : ℝ) ^ (4 * C₁ + 1))) ^ d / 2 := by
  set x : ℝ := (m : ℝ) with hxdef
  have hx0 : 0 < x := by linarith
  have hE : ((m ^ (2 * C₁) + 1 : ℕ) : ℝ) ≤ 2 * x ^ (2 * C₁) := by
    push_cast; have : 1 ≤ x ^ (2 * C₁) := one_le_pow₀ hm; linarith
  have hN : (⌈Real.exp (cw / 2 * x)⌉₊ : ℝ) ≤ 2 * Real.exp (cw / 2 * x) := by
    have h1 := Nat.ceil_lt_add_one (Real.exp_pos (cw / 2 * x)).le
    have h2 : 1 ≤ Real.exp (cw / 2 * x) := Real.one_le_exp (by positivity)
    linarith
  have hU : Real.exp (-u) ≤ Real.exp Cw * Real.exp (-(cw * x)) := by
    rw [← Real.exp_add]; apply Real.exp_le_exp.2; linarith
  have hee : Real.exp (cw / 2 * x) * Real.exp (-(cw * x)) = Real.exp (-(cw / 2 * x)) := by
    rw [← Real.exp_add]; congr 1; ring
  set A := 4 * Nf * Cv * Real.exp Cw * x ^ (2 * C₁) * Real.exp (-(cw / 2 * x))
  have hLHS : ((m ^ (2 * C₁) + 1 : ℕ) : ℝ) * (⌈Real.exp (cw / 2 * x)⌉₊ : ℝ) * Nf *
      (Cv * Real.exp (-u)) ≤ A := by
    calc _ ≤ (2 * x ^ (2 * C₁)) * (2 * Real.exp (cw / 2 * x)) * Nf *
          (Cv * (Real.exp Cw * Real.exp (-(cw * x)))) := by gcongr
      _ = 4 * Nf * Cv * Real.exp Cw * x ^ (2 * C₁) *
          (Real.exp (cw / 2 * x) * Real.exp (-(cw * x))) := by ring
      _ = A := by rw [hee]
  set P := (2 * (Cv + 1)) ^ d * x ^ ((4 * C₁ + 1) * d)
  have hP : 0 < P := by positivity
  have hR : (1 / (2 * (Cv + 1) * x ^ (4 * C₁ + 1))) ^ d / 2 = 1 / (2 * P) := by
    rw [div_pow, one_pow, mul_pow, ← pow_mul]; ring
  have hAP : A * (2 * P) = 1 / 2 * (16 * Nf * Cv * Real.exp Cw * (2 * (Cv + 1)) ^ d *
      x ^ (2 * C₁ + (4 * C₁ + 1) * d) * Real.exp (-(cw / 2 * x))) := by
    rw [pow_add]; ring
  have hA : A < 1 / (2 * P) := by
    rw [lt_div_iff₀ (by positivity), hAP]; linarith
  rw [hR]; exact hLHS.trans_lt hA

end MumfordTateTateForms
