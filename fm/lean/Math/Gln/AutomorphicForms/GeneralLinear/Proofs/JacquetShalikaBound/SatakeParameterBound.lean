import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetShalikaBound.SeriesBound

open Complex
noncomputable section
namespace GeneralLinearForms.Proofs₂.JacquetShalikaSeriesBound
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.JacquetShalikaBound

theorem hasSum_fin1 (n : ℕ) (s : (Fin n → ℤ) → ℂ) (X L : ℂ)
    (h : HasSum (fun j : ℕ => s (pad n fun _ : Fin 1 => j) * X ^ j) L) :
    HasSum (fun μ : Fin 1 → ℕ => s (pad n μ) * (fun _ => (1 : ℂ)) (pad 1 μ) * X ^ ∑ i, μ i) L := by
  have e : (fun μ : Fin 1 → ℕ => s (pad n μ) * (fun _ => (1 : ℂ)) (pad 1 μ) * X ^ ∑ i, μ i) =
      (fun j : ℕ => s (pad n fun _ : Fin 1 => j) * X ^ j) ∘ (Equiv.funUnique (Fin 1) ℕ) := by
    funext μ
    have hμ : μ = fun _ => μ 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    rw [hμ]
    simp [Equiv.funUnique]
  rw [e, Equiv.hasSum_iff]
  exact h

theorem main : SymmetricFunctions.St_cauchy → SatakeBoundOfPieriSummable := by
  intro hC n a s Q hn hQ hP hs0 hsum z hz
  by_contra hlt
  push Not at hlt
  have hz0 : z ≠ 0 := by
    rintro rfl
    simp at hlt
    linarith
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz0
  have hA : 0 ≤ ∑' j : ℕ, ‖s (pad n fun _ : Fin 1 => j)‖ ^ 2 / Q ^ j :=
    tsum_nonneg fun j => by positivity
  have hK : 0 ≤ ((a.erase z).map fun w => 1 + ‖w‖ * ‖z‖⁻¹).prod :=
    Multiset.prod_nonneg fun x hx => by
      obtain ⟨y, -, rfl⟩ := Multiset.mem_map.1 hx
      positivity
  have hS : 0 < ‖s 0‖ := norm_pos_iff.2 hs0
  obtain ⟨t, l, ht0, ht1, hl, hlt2⟩ := exists_params_mul_lt _ _ _ hA hK hS
  have hXn : ‖(t : ℂ) * z⁻¹‖ = t * ‖z‖⁻¹ := by
    rw [norm_mul, norm_inv, Complex.norm_of_nonneg ht0]
  have hr : Q * ‖(t : ℂ) * z⁻¹‖ ^ 2 ≤ t ^ 2 := by
    rw [hXn, mul_pow, inv_pow]
    have : Q / ‖z‖ ^ 2 ≤ 1 := (div_le_one (by positivity)).2 hlt
    calc Q * (t ^ 2 * (‖z‖ ^ 2)⁻¹) = t ^ 2 * (Q / ‖z‖ ^ 2) := by ring
      _ ≤ t ^ 2 * 1 := by gcongr
      _ = t ^ 2 := mul_one _
  have hr1 : Q * ‖(t : ℂ) * z⁻¹‖ ^ 2 ≤ t := hr.trans (by nlinarith)
  have hrlt : Q * ‖(t : ℂ) * z⁻¹‖ ^ 2 < 1 := by linarith
  obtain ⟨hsm, hbd⟩ := series_bound (fun j => s (pad n fun _ : Fin 1 => j)) Q hQ hsum _ hrlt l hl
  have hcau := hC n 1 a {1} s (fun _ => 1) _ _ (by omega) hP pieri_one (hasSum_fin1 n s _ _ hsm.hasSum)
  rw [tensor_singleton_one₃, mul_one, eul_erase a z _ hz] at hcau
  have hzX : z * ((t : ℂ) * z⁻¹) = t := by field_simp
  rw [hzX] at hcau
  have hE := eul_bound (a.erase z) ((t : ℂ) * z⁻¹) ‖z‖⁻¹ (by
    rw [hXn]
    calc t * ‖z‖⁻¹ ≤ 1 * ‖z‖⁻¹ := by gcongr
      _ = ‖z‖⁻¹ := one_mul _)
  have h1t : ‖(1 : ℂ) - t‖ = 1 - t := by
    have : (1 : ℂ) - t = ((1 - t : ℝ) : ℂ) := by push_cast; ring
    rw [this, Complex.norm_of_nonneg (by linarith)]
  have key := congrArg norm hcau
  rw [norm_mul, norm_mul, h1t] at key
  have hr' : 0 < 1 - Q * ‖(t : ℂ) * z⁻¹‖ ^ 2 := by linarith
  have hq : (1 - Q * ‖(t : ℂ) * z⁻¹‖ ^ 2)⁻¹ * (1 - t) ≤ 1 := by
    rw [inv_mul_le_iff₀ hr']; linarith
  have hB : (l / 2 * (∑' j : ℕ, ‖s (pad n fun _ : Fin 1 => j)‖ ^ 2 / Q ^ j) +
      1 / (2 * l) * (1 - Q * ‖(t : ℂ) * z⁻¹‖ ^ 2)⁻¹) * (1 - t) ≤
      l / 2 * (∑' j : ℕ, ‖s (pad n fun _ : Fin 1 => j)‖ ^ 2 / Q ^ j) * (1 - t) + 1 / (2 * l) := by
    have h2 := mul_le_mul_of_nonneg_left hq (by positivity : (0 : ℝ) ≤ 1 / (2 * l))
    nlinarith
  have h1t0 : 0 ≤ 1 - t := by linarith
  have hL1 := mul_le_mul_of_nonneg_right hbd h1t0
  have hL2 := mul_le_mul hL1 hE (norm_nonneg _) ((mul_nonneg (norm_nonneg _) h1t0).trans hL1)
  have hL3 := mul_le_mul_of_nonneg_right (hL1.trans hB) hK
  nlinarith

end GeneralLinearForms.Proofs₂.JacquetShalikaSeriesBound
