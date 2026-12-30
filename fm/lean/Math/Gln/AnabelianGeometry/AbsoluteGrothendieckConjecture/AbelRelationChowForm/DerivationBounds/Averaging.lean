import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AbelRelationChowForm.DerivationBounds.AveragingWeights

namespace AbsoluteGrothendieck.PointsSpecialisationsForms.X2
open Finset Polynomial AbsoluteGrothendieck.GaussFields.HyodoTheorem
noncomputable section
variable {CC : Type} [NontriviallyNormedField CC] [IsUltrametricDist CC] [CompleteSpace CC] [CharZero CC]
  [IsAlgClosed CC]

theorem x2_avg {p : ℕ} [Fact p.Prime] (K L : Subfield CC) (D : CC → CC) (Λ : ℝ)
    (hp : ‖(p : CC)‖ = (p : ℝ)⁻¹) (hKL : K ≤ L) (hKc : IsClosed (K : Set CC))
    (hdK : closure {s : CC | isAlgebraicOverSubfield K s} = Set.univ) (hLa : ∀ z ∈ L, isAlgebraicOverSubfield K z)
    (hDL : ∀ a ∈ L, D a ∈ L) (hadd : ∀ a ∈ L, ∀ b ∈ L, D (a + b) = D a + D b)
    (hmul : ∀ a ∈ L, ∀ b ∈ L, D (a * b) = a * D b + b * D a) (hΛ : 0 < Λ)
    (hK : ∀ a ∈ K, ∀ n : ℕ, ‖D^[n] a‖ ≤ Λ ^ n * ‖a‖)
    (hLb : ∀ z ∈ L, ∃ C : ℝ, ∀ n : ℕ, ‖D^[n] z‖ ≤ C * Λ ^ n)
    (t : CC) (hρ : ‖t‖ * Λ * p < 1) (z : CC) (hz : z ∈ L) (C : ℝ) (hC : ∀ n : ℕ, ‖D^[n] z‖ ≤ C * Λ ^ n)
    (m : ℕ) (hm : 2 ≤ m) (hpm : ¬ p ∣ m) (ζ : CC) (hζ : IsPrimitiveRoot ζ m) :
    ‖t * D z‖ ≤ max ‖z‖ (C * (‖t‖ * Λ * p) ^ (m + 1)) := by
  have hpp : p.Prime := Fact.out
  have hp0 : (0 : ℝ) ≤ p := by exact_mod_cast hpp.pos.le
  set ρ := ‖t‖ * Λ * p with hρdef
  have hρ0 : 0 ≤ ρ := by positivity
  set f := x2_ser D t z with hfdef
  have hsf : Summable (fun n => ‖f n‖) := summable_norm_flowSeries hpp hp D t z Λ C hΛ.le hρ hC
  have hC0 : 0 ≤ C := by have := hC 0; simp at this; exact (norm_nonneg z).trans this
  have hζn : ‖ζ‖ = 1 := by
    have h := congrArg norm hζ.pow_eq_one
    rw [norm_pow, norm_one] at h
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg ζ) (by omega)).mp h
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have hser : ∀ (j n : ℕ), x2_ser D (ζ ^ j * t) z n = (ζ ^ j) ^ n * f n := fun j n => by
    rw [hfdef]; unfold x2_ser; rw [mul_pow]; ring
  have hsj : ∀ j ∈ range m, Summable (fun n => (ζ ^ j)⁻¹ * ((ζ ^ j) ^ n * f n)) := fun j _ => by
    refine Summable.of_norm_bounded hsf fun n => ?_
    rw [norm_mul, norm_mul, norm_inv, norm_pow, norm_pow, norm_pow, hζn]; simp
  set e : ℕ → CC := fun n => ∑ j ∈ range m, (ζ ^ n * ζ⁻¹) ^ j with hedef
  have hen : ∀ n, ‖e n‖ ≤ 1 := fun n => by
    by_cases h : ζ ^ n * ζ⁻¹ = 1
    · rw [hedef]; dsimp only; rw [geom_sum_eq_natCast_of_eq_one m ζ n h]; exact IsUltrametricDist.norm_natCast_le_one CC m
    · rw [hedef]; dsimp only; rw [geom_sum_eq_zero_of_isPrimitiveRoot m ζ hζ n h]; simp
  have hS : ∑ j ∈ range m, (ζ ^ j)⁻¹ * x2_phi D (ζ ^ j * t) z = ∑' n, e n * f n := by
    unfold x2_phi
    simp_rw [hser, ← tsum_mul_left]
    rw [← Summable.tsum_finsetSum hsj]
    refine tsum_congr fun n => ?_
    rw [hedef]; dsimp only; rw [sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_pow, inv_pow, ← pow_mul, ← pow_mul, mul_comm n j]; ring
  have hSn : ‖∑ j ∈ range m, (ζ ^ j)⁻¹ * x2_phi D (ζ ^ j * t) z‖ ≤ ‖z‖ := by
    obtain ⟨j, -, hj⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
      (⟨0, mem_range.mpr (by omega : 0 < m)⟩ : (range m).Nonempty) (fun j => (ζ ^ j)⁻¹ * x2_phi D (ζ ^ j * t) z)
    refine hj.trans ?_
    rw [norm_mul, norm_inv, norm_pow, hζn, one_pow, inv_one, one_mul]
    refine x2_phi_le K L D Λ hp hKL hKc hdK hLa hDL hadd hmul hΛ hK hLb _ ?_ z hz
    rw [norm_mul, norm_pow, hζn, one_pow, one_mul]; exact hρ
  have hsum : Summable (fun n => e n * f n) := by
    refine Summable.of_norm_bounded hsf fun n => ?_
    rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (hen n)
  rw [hS, hsum.tsum_eq_add_tsum_ite 1] at hSn
  have he1 : e 1 = m := by
    rw [hedef]; dsimp only; exact geom_sum_eq_natCast_of_eq_one m ζ 1 (by rw [pow_one, mul_inv_cancel₀ hζ0])
  have hf1 : f 1 = t * D z := by rw [hfdef]; unfold x2_ser; simp
  rw [he1, hf1] at hSn
  set T := ∑' n, ite (n = 1) 0 (e n * f n) with hT
  have hTn : ‖T‖ ≤ C * ρ ^ (m + 1) := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n => ?_
    by_cases h1 : n = 1
    · rw [if_pos h1, norm_zero]; positivity
    rw [if_neg h1]
    by_cases h : ζ ^ n * ζ⁻¹ = 1
    · have hn := x2_big m hm ζ hζ n h1 h
      rw [norm_mul]
      refine (mul_le_of_le_one_left (norm_nonneg _) (hen n)).trans ?_
      refine (x2_ser_bd hpp hp D t z Λ C hC n).trans ?_
      exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hρ0 hρ.le hn) hC0
    · rw [hedef]; dsimp only; rw [geom_sum_eq_zero_of_isPrimitiveRoot m ζ hζ n h, zero_mul, norm_zero]; positivity
  have hpK1 : ‖(p : CC)‖ < 1 := by
    rw [hp]; exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hpp.one_lt)
  have hmn : ‖(m : CC)‖ = 1 := AbsoluteGrothendieck.PadicPeriodAnalysis.RungeTheorem.norm_natCast_eq_one_of_not_dvd₂ hpp hpK1 hpm
  have h3 := IsUltrametricDist.norm_add_le_max ((m : CC) * (t * D z) + T) (-T)
  rw [add_neg_cancel_right, norm_neg, norm_mul, hmn, one_mul] at h3
  exact h3.trans (max_le_max hSn hTn)

end
end AbsoluteGrothendieck.PointsSpecialisationsForms.X2
