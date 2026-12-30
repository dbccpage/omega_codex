import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.NormalizedPowerSeries
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.TriangularTateAlgebras.Coordinates.GaussNormEstimates

namespace AbsoluteGrothendieck.UltrametricPolydiscs

open MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

theorem co_B_core {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K]
    {σ : Type} [Fintype σ] (β : K) (H u₁ u₂ u₃ : MvPowerSeries σ K)
    (hp : ‖(p : K)‖ ≤ ‖β‖ ^ (p - 1)) (hb : ‖β‖ < 1) (hH : IsInUnitTateAlgebra H) (h1 : IsInUnitTateAlgebra u₁) (h2 : IsInUnitTateAlgebra u₂)
    (h3 : IsInUnitTateAlgebra u₃) (hH1 : gn H < 1) (g1 : gn u₁ ≤ 1) (g2 : gn u₂ ≤ 1) (g3 : gn u₃ ≤ 1)
    (heq : (1 + H) ^ p * ((1 + C (β ^ p) * u₁) * (1 + C (β ^ p) * u₂)) = 1 + C (β ^ p) * u₃) :
    ∃ η : MvPowerSeries σ K, IsInUnitTateAlgebra η ∧ gn η ≤ 1 ∧ H = C β * η ∧
      gn (u₃ - u₁ - u₂ - (η ^ p + C ((p : K) / β ^ (p - 1)) * η)) < 1 := by
  have hpr : p.Prime := Fact.out
  have hQ := co_Q_core p (K := K) (σ := σ) β
  obtain ⟨q, rfl⟩ : ∃ q, p = q + 2 := ⟨p - 2, by have := hpr.two_le; omega⟩
  have hq1 : q + 2 - 1 = q + 1 := by omega
  rw [hq1] at hp hQ ⊢
  have hp0 : (0 : ℝ) < ‖((q + 2 : ℕ) : K)‖ := norm_pos_iff.mpr (Nat.cast_ne_zero.mpr (by omega))
  have hβ : β ≠ 0 := by
    rintro rfl
    rw [norm_zero, zero_pow (by omega)] at hp
    linarith
  have hr : 0 < ‖β‖ := norm_pos_iff.mpr hβ
  have hbp : ‖β ^ (q + 2)‖ < 1 := by
    rw [norm_pow]; exact pow_lt_one₀ hr.le hb (by omega)
  obtain ⟨v, hv⟩ : ∃ v : MvPowerSeries σ K, v = u₁ + u₂ + C (β ^ (q + 2)) * (u₁ * u₂) := ⟨_, rfl⟩
  have hRv : IsInUnitTateAlgebra v := hv ▸ (h1.add h2).add ((isInUnitTateAlgebra_C _).mul (h1.mul h2))
  have hgv : gn v ≤ 1 := by
    rw [hv]
    exact co_le1_add (h1.add h2) ((isInUnitTateAlgebra_C _).mul (h1.mul h2)) (co_le1_add h1 h2 g1 g2)
      ((co_le_C (co_le1_mul h1 h2 g1 g2)).trans hbp.le)
  have hRw : IsInUnitTateAlgebra (C (β ^ (q + 2)) * v) := (isInUnitTateAlgebra_C _).mul hRv
  have hgw : gn (C (β ^ (q + 2)) * v) < 1 := lt_of_le_of_lt (co_le_C hgv) hbp
  have hD : ((1 + H) ^ (q + 2) - 1) * (1 + C (β ^ (q + 2)) * v) =
      C (β ^ (q + 2)) * (u₃ - v) := by
    rw [hv]; linear_combination heq
  have hRD : IsInUnitTateAlgebra ((1 + H) ^ (q + 2) - 1) := ((isInUnitTateAlgebra_one.add hH).pow _).sub isInUnitTateAlgebra_one
  have hgD : gn ((1 + H) ^ (q + 2) - 1) ≤ ‖β‖ ^ (q + 2) := by
    have e1 := gaussNorm_mul₂ hRD (isInUnitTateAlgebra_one.add hRw)
    rw [gaussNorm_one_add_of_lt_one hRw hgw, mul_one, hD, gaussNorm_C_mul, norm_pow] at e1
    rw [← e1]
    calc ‖β‖ ^ (q + 2) * gn (u₃ - v) ≤ ‖β‖ ^ (q + 2) * 1 := by
          gcongr; exact (gaussNorm_sub_le_max h3 hRv).trans (max_le g3 hgv)
      _ = _ := mul_one _
  have ht : gn H ≤ ‖β‖ := by
    by_contra hlt
    rw [not_le] at hlt
    set t := gn H with ht_def
    have ht0 : 0 < t := lt_of_le_of_lt hr.le hlt
    have hexp : (1 + H) ^ (q + 2) - 1 = H ^ (q + 2) +
        ((∑ j ∈ Finset.range q, H ^ (j + 1 + 1) * C (((q + 2).choose (j + 1 + 1) : ℕ) : K)) +
          H * C (((q + 2 : ℕ) : ℕ) : K)) := by
      rw [add_comm (1 : MvPowerSeries σ K) H, co_binom]
      simp only [map_natCast]
      ring
    have hRE : IsInUnitTateAlgebra ((∑ j ∈ Finset.range q, H ^ (j + 1 + 1) *
        C (((q + 2).choose (j + 1 + 1) : ℕ) : K)) + H * C (((q + 2 : ℕ) : ℕ) : K)) :=
      (isInUnitTateAlgebra_sum _ fun j _ => (hH.pow _).mul (isInUnitTateAlgebra_C _)).add (hH.mul (isInUnitTateAlgebra_C _))
    have hgE : gn ((∑ j ∈ Finset.range q, H ^ (j + 1 + 1) *
        C (((q + 2).choose (j + 1 + 1) : ℕ) : K)) + H * C (((q + 2 : ℕ) : ℕ) : K)) ≤
        ‖((q + 2 : ℕ) : K)‖ * t := by
      have hb0 : 0 ≤ ‖((q + 2 : ℕ) : K)‖ * t := by positivity
      refine (gaussNorm_add_le_max₂ (isInUnitTateAlgebra_sum _ fun j _ => (hH.pow _).mul (isInUnitTateAlgebra_C _)) (hH.mul (isInUnitTateAlgebra_C _))).trans
        (max_le (gaussNorm_sum_le _ hb0 fun j hj => ⟨(hH.pow _).mul (isInUnitTateAlgebra_C _), ?_⟩) ?_)
      · have hj' : j < q := Finset.mem_range.mp hj
        refine (gaussNorm_mul_le₂ (hH.pow _) (isInUnitTateAlgebra_C _)).trans ?_
        rw [gaussNorm_pow₂ hH, gaussNorm_C₂, mul_comm]
        gcongr
        · exact co_norm_choose hpr (by omega) (by omega)
        · exact pow_le_of_le_one ht0.le hH1.le (by omega)
      · refine (gaussNorm_mul_le₂ hH (isInUnitTateAlgebra_C _)).trans ?_
        rw [gaussNorm_C₂, mul_comm]
    have hlt2 : ‖((q + 2 : ℕ) : K)‖ * t < t ^ (q + 2) := by
      calc ‖((q + 2 : ℕ) : K)‖ * t ≤ ‖β‖ ^ (q + 1) * t := by gcongr
        _ < t ^ (q + 1) * t := by gcongr
        _ = t ^ (q + 2) := by ring
    have hge := gaussNorm_le_gaussNorm_add_of_lt (hH.pow (q + 2)) hRE (by rw [gaussNorm_pow₂ hH]; exact lt_of_le_of_lt hgE hlt2)
    rw [← hexp, gaussNorm_pow₂ hH] at hge
    have : ‖β‖ ^ (q + 2) < t ^ (q + 2) := by gcongr
    linarith
  obtain ⟨η, hη⟩ : ∃ η : MvPowerSeries σ K, η = C β⁻¹ * H := ⟨_, rfl⟩
  have hHη : H = C β * η := by
    rw [hη, ← mul_assoc, ← map_mul, mul_inv_cancel₀ hβ, map_one, one_mul]
  have hRη : IsInUnitTateAlgebra η := hη ▸ (isInUnitTateAlgebra_C _).mul hH
  have hgη : gn η ≤ 1 := by
    rw [hη, gaussNorm_C_mul, norm_inv, inv_mul_le_iff₀ hr, mul_one]; exact ht
  refine ⟨η, hRη, hgη, hHη, ?_⟩
  obtain ⟨hRQ, hgQ⟩ := hQ η hp hb hRη hgη
  have hυ : ‖((q + 2 : ℕ) : K) / β ^ (q + 1)‖ ≤ 1 := by
    rw [norm_div, norm_pow, div_le_one (pow_pos hr _)]; exact hp
  have hRP : IsInUnitTateAlgebra (η ^ (q + 2) + C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * η) :=
    (hRη.pow _).add ((isInUnitTateAlgebra_C _).mul hRη)
  have hgP : gn (η ^ (q + 2) + C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * η) ≤ 1 :=
    co_le1_add (hRη.pow _) ((isInUnitTateAlgebra_C _).mul hRη)
      (by rw [gaussNorm_pow₂ hRη]; exact pow_le_one₀ (gaussNorm_nonneg₂ _) hgη) ((co_le_C hgη).trans hυ)
  have hgQ1 : gn (ScaledPthPowerSeries (q + 2) β η) ≤ 1 := by
    have e : ScaledPthPowerSeries (q + 2) β η = (η ^ (q + 2) + C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * η) +
        (ScaledPthPowerSeries (q + 2) β η - (η ^ (q + 2) + C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * η)) := by ring
    rw [e]; exact co_le1_add hRP (hRQ.sub hRP) hgP hgQ.le
  have hDQ : (1 + H) ^ (q + 2) - 1 = C (β ^ (q + 2)) * ScaledPthPowerSeries (q + 2) β η := by
    unfold ScaledPthPowerSeries
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (pow_ne_zero _ hβ), map_one, one_mul, ← hHη]
  have hcan : ∀ x y : MvPowerSeries σ K, C (β ^ (q + 2)) * x = C (β ^ (q + 2)) * y → x = y := by
    intro x y hxy
    have := congrArg (fun w => C ((β ^ (q + 2))⁻¹) * w) hxy
    simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (pow_ne_zero _ hβ), map_one, one_mul] at this
    exact this
  have hQv : ScaledPthPowerSeries (q + 2) β η * (1 + C (β ^ (q + 2)) * v) = u₃ - v :=
    hcan _ _ (by rw [← mul_assoc, ← hDQ]; exact hD)
  have hkey : u₃ - u₁ - u₂ - ScaledPthPowerSeries (q + 2) β η =
      C (β ^ (q + 2)) * (u₁ * u₂ + ScaledPthPowerSeries (q + 2) β η * v) := by
    linear_combination (-1 : MvPowerSeries σ K) * hQv + hv
  have hRQ' : IsInUnitTateAlgebra (u₃ - u₁ - u₂ - ScaledPthPowerSeries (q + 2) β η) := ((h3.sub h1).sub h2).sub hRQ
  have hg1 : gn (u₃ - u₁ - u₂ - ScaledPthPowerSeries (q + 2) β η) < 1 := by
    rw [hkey]
    exact lt_of_le_of_lt (co_le_C (co_le1_add (h1.mul h2) (hRQ.mul hRv) (co_le1_mul h1 h2 g1 g2)
      (co_le1_mul hRQ hRv hgQ1 hgv))) hbp
  have e2 : u₃ - u₁ - u₂ - (η ^ (q + 2) + C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * η) =
      (u₃ - u₁ - u₂ - ScaledPthPowerSeries (q + 2) β η) +
        (ScaledPthPowerSeries (q + 2) β η - (η ^ (q + 2) + C (((q + 2 : ℕ) : K) / β ^ (q + 1)) * η)) := by ring
  rw [e2]
  exact lt_of_le_of_lt (gaussNorm_add_le_max₂ hRQ' (hRQ.sub hRP)) (max_lt hg1 hgQ)

theorem co_B : ScaledPthPowerStep p := by
  intro K _ _ _ σ _ β H u₁ u₂ u₃ hp hb hH h1 h2 h3 hH1 g1 g2 g3 heq
  exact co_B_core p β H u₁ u₂ u₃ hp hb hH h1 h2 h3 hH1 g1 g2 g3 heq

end

end AbsoluteGrothendieck.UltrametricPolydiscs
