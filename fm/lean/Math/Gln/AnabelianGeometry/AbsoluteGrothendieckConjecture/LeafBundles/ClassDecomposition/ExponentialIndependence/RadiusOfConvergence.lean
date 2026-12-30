import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ExponentialIndependence.FactorialNorms

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs PowerSeries Filter Topology

noncomputable section

theorem expConvergenceRadius_pos_of_prime {p : ℕ} (hp : p.Prime) : 0 < expConvergenceRadius p := by
  have : Fact p.Prime := ⟨hp⟩
  exact AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pos

theorem expConvergenceRadius_lt_one₃ {p : ℕ} (hp : p.Prime) : expConvergenceRadius p < 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h1 : expConvergenceRadius p ^ (p - 1) = (p : ℝ)⁻¹ := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.padicExpRadius_pow
  have h2 : (p : ℝ)⁻¹ < 1 := AbsoluteGrothendieck.PadicPeriodAnalysis.KummerTheory.inv_prime_lt_one₃
  by_contra hc
  have : 1 ≤ expConvergenceRadius p ^ (p - 1) := one_le_pow₀ (not_lt.mp hc)
  linarith

theorem e1_coeffE {K : Type*} [Field K] [CharZero K] (μ : K) (n : ℕ) :
    coeff n (rescale μ (exp K)) = μ ^ n * ((n.factorial : ℕ) : K)⁻¹ := by
  rw [coeff_rescale, coeff_exp]
  simp

theorem e1_cmp (ω : ℝ) (hω0 : 0 < ω) (hω1 : ω < 1) (ν : ℕ → ℝ)
    (hν : ∀ n, ω ^ (n - 1) ≤ ν n) (P : ℕ) (hP : ν P = ω ^ (P - 1))
    (hadd : ∀ r, r < P → ν (P + r) = ν P * ν r) (u : ℕ → ℝ) (d : ℕ)
    (hd : 0 < u d) (hmax : ∀ j, u j ≤ u d) (hlast : ∀ j, d < j → u j < u d) (hdP : d < P)
    (htail : u (P + d) < ω * u d) (j : ℕ) (hj : j ≤ P + d) (hjd : j ≠ d) :
    u j / (ω ^ j * ν (P + d - j)) < u d / (ω ^ d * ν P) := by
  have hνpos : ∀ n, 0 < ν n := fun n => lt_of_lt_of_le (pow_pos hω0 _) (hν n)
  rw [div_lt_div_iff₀ (mul_pos (pow_pos hω0 _) (hνpos _)) (mul_pos (pow_pos hω0 _) (hνpos _))]
  rcases lt_or_gt_of_ne hjd with hlt | hgt
  · obtain ⟨r, rfl⟩ : ∃ r, d = j + (r + 1) := ⟨d - j - 1, by omega⟩
    have hidx : P + (j + (r + 1)) - j = P + (r + 1) := by omega
    rw [hidx, hadd (r + 1) (by omega)]
    have h1 : ω ^ (r + 1) < ν (r + 1) := by
      calc ω ^ (r + 1) = ω ^ r * ω := pow_succ _ _
        _ < ω ^ r * 1 := mul_lt_mul_of_pos_left hω1 (pow_pos hω0 _)
        _ = ω ^ (r + 1 - 1) := by simp
        _ ≤ ν (r + 1) := hν _
    rw [pow_add]
    have hA : 0 < u (j + (r + 1)) * (ω ^ j * ν P) := mul_pos hd (mul_pos (pow_pos hω0 _) (hνpos _))
    calc u j * (ω ^ j * ω ^ (r + 1) * ν P)
        ≤ u (j + (r + 1)) * (ω ^ j * ω ^ (r + 1) * ν P) :=
          mul_le_mul_of_nonneg_right (hmax j)
            (mul_nonneg (mul_nonneg (pow_pos hω0 _).le (pow_pos hω0 _).le) (hνpos _).le)
      _ = u (j + (r + 1)) * (ω ^ j * ν P) * ω ^ (r + 1) := by ring
      _ < u (j + (r + 1)) * (ω ^ j * ν P) * ν (r + 1) := mul_lt_mul_of_pos_left h1 hA
      _ = u (j + (r + 1)) * (ω ^ j * (ν P * ν (r + 1))) := by ring
  · rcases lt_or_eq_of_le hj with hjn | rfl
    · obtain ⟨i, hi⟩ : ∃ i, P + d - j = i + 1 := ⟨P + d - j - 1, by omega⟩
      rw [hi, hP]
      have key : ω ^ d * ω ^ (P - 1) ≤ ω ^ j * ν (i + 1) := by
        calc ω ^ d * ω ^ (P - 1) = ω ^ j * ω ^ (i + 1 - 1) := by
              rw [← pow_add, ← pow_add]; congr 1; omega
          _ ≤ ω ^ j * ν (i + 1) :=
              mul_le_mul_of_nonneg_left (hν _) (pow_pos hω0 _).le
      have hpos : 0 < ω ^ d * ω ^ (P - 1) := mul_pos (pow_pos hω0 _) (pow_pos hω0 _)
      calc u j * (ω ^ d * ω ^ (P - 1)) < u d * (ω ^ d * ω ^ (P - 1)) :=
            mul_lt_mul_of_pos_right (hlast j hgt) hpos
        _ ≤ u d * (ω ^ j * ν (i + 1)) := mul_le_mul_of_nonneg_left key hd.le
    · rw [Nat.sub_self, hP]
      have h0 : 1 ≤ ν 0 := by simpa using hν 0
      have hpos : 0 < ω ^ d * ω ^ (P - 1) := mul_pos (pow_pos hω0 _) (pow_pos hω0 _)
      have heq : ω ^ (P + d) = ω ^ d * ω ^ (P - 1) * ω := by
        rw [← pow_add, ← pow_succ]; congr 1; omega
      calc u (P + d) * (ω ^ d * ω ^ (P - 1)) < ω * u d * (ω ^ d * ω ^ (P - 1)) :=
            mul_lt_mul_of_pos_right htail hpos
        _ = u d * ω ^ (P + d) := by rw [heq]; ring
        _ ≤ u d * (ω ^ (P + d) * ν 0) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (pow_pos hω0 _).le h0) hd.le

theorem eq_zero_of_restricted_exp_mul {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CharZero K] {p : ℕ}
    (hp : p.Prime) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹) {ρ : ℝ} (_hρ : 0 < ρ) (μ : K)
    (hμ : AbsoluteGrothendieck.PadicPeriodAnalysis.Defs.expConvergenceRadius p < ρ * ‖μ‖) (h : PowerSeries K) (hh : PowerSeries.IsRestricted ρ h)
    (hG : PowerSeries.IsRestricted ρ (PowerSeries.rescale μ (PowerSeries.exp K) * h)) : h = 0 := by
  by_contra hne
  have hω0 : 0 < expConvergenceRadius p := expConvergenceRadius_pos_of_prime hp
  have hω1 : expConvergenceRadius p < 1 := expConvergenceRadius_lt_one₃ hp
  have hm : 0 < ‖μ‖ := by
    by_contra hc
    have : ‖μ‖ = 0 := le_antisymm (not_lt.mp hc) (norm_nonneg _)
    rw [this, mul_zero] at hμ
    linarith
  have ht0 : 0 < expConvergenceRadius p / ‖μ‖ := div_pos hω0 hm
  have htρ : expConvergenceRadius p / ‖μ‖ ≤ ρ := by rw [div_le_iff₀ hm]; exact hμ.le
  let u : ℕ → ℝ := fun j => ‖coeff j h‖ * (expConvergenceRadius p / ‖μ‖) ^ j
  have hu0 : ∀ j, 0 ≤ u j := fun j => mul_nonneg (norm_nonneg _) (pow_pos ht0 _).le
  have hut : Tendsto u atTop (𝓝 0) := by
    have hh' := (isRestricted_iff' ρ h).1 hh
    refine squeeze_zero hu0 (fun j => ?_) hh'
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht0.le htρ j) (norm_nonneg _)
  have hune : ∃ j, u j ≠ 0 := by
    obtain ⟨j, hj⟩ : ∃ j, coeff j h ≠ 0 := by
      by_contra hc
      exact hne (PowerSeries.ext (fun j => by
        by_contra hj; exact hc ⟨j, by simpa using hj⟩))
    exact ⟨j, mul_ne_zero (norm_ne_zero_iff.2 hj) (pow_ne_zero _ ht0.ne')⟩
  obtain ⟨d, hd, hmax, hlast⟩ := exists_last_max_of_tendsto_zero u hu0 hut hune
  have hG' := (isRestricted_iff' ρ _).1 hG
  have hev1 : ∀ᶠ n in atTop,
      ‖coeff n (rescale μ (exp K) * h)‖ * ρ ^ n < u d * expConvergenceRadius p :=
    hG'.eventually (gt_mem_nhds (mul_pos hd hω0))
  have hev2 : ∀ᶠ n in atTop, u n < expConvergenceRadius p * u d :=
    hut.eventually (gt_mem_nhds (mul_pos hω0 hd))
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hev1.and hev2)
  have hPbig : N + d + 1 < p ^ (N + d + 1) := Nat.lt_pow_self hp.one_lt
  obtain ⟨h1, h2⟩ := hN (p ^ (N + d + 1) + d) (by omega)
  have hdP : d < p ^ (N + d + 1) := by omega
  have hνP := fact_ppow (K := K) hp hpK (N + d + 1)
  have hterm : ∀ n j, j ≤ n → ‖coeff j h * coeff (n - j) (rescale μ (exp K))‖ =
      ‖μ‖ ^ n * (u j / (expConvergenceRadius p ^ j * ‖(((n - j).factorial : ℕ) : K)‖)) := by
    intro n j hj
    have hνp : 0 < ‖(((n - j).factorial : ℕ) : K)‖ :=
      lt_of_lt_of_le (pow_pos hω0 _) (fact_ge hp hpK _)
    rw [e1_coeffE, norm_mul, norm_mul, norm_pow, norm_inv]
    have hmn : ‖μ‖ ^ n = ‖μ‖ ^ j * ‖μ‖ ^ (n - j) := by rw [← pow_add, Nat.add_sub_cancel' hj]
    simp only [u]
    rw [hmn, div_pow]
    field_simp
  have hsum : ∀ n, coeff n (rescale μ (exp K) * h) =
      ∑ j ∈ Finset.range (n + 1), coeff j h * coeff (n - j) (rescale μ (exp K)) := by
    intro n
    rw [mul_comm, coeff_mul]
    exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => coeff a h * coeff b (rescale μ (exp K))) n
  set P := p ^ (N + d + 1) with hPdef
  have hGn : ‖coeff (P + d) (rescale μ (exp K) * h)‖ =
      ‖μ‖ ^ (P + d) * (u d / (expConvergenceRadius p ^ d * ‖((P.factorial : ℕ) : K)‖)) := by
    rw [hsum, norm_sum_eq_of_dominant_term _ _ d (Finset.mem_range.2 (by omega))]
    · rw [hterm _ _ (by omega), Nat.add_sub_cancel]
    · intro j hj hjd
      have hj' : j ≤ P + d := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [hterm _ _ hj', hterm _ _ (by omega), Nat.add_sub_cancel]
      refine mul_lt_mul_of_pos_left ?_ (pow_pos hm _)
      exact e1_cmp (expConvergenceRadius p) hω0 hω1 (fun n => ‖((n.factorial : ℕ) : K)‖)
        (fun n => fact_ge hp hpK n) P hνP
        (fun r hr => fact_add hp hpK (N + d + 1) r hr) u d hd hmax hlast hdP h2 j hj' hjd
  have hfin : u d * expConvergenceRadius p ≤ ‖coeff (P + d) (rescale μ (exp K) * h)‖ * ρ ^ (P + d) := by
    rw [hGn, hνP]
    have hq : expConvergenceRadius p ^ (P + d) ≤ (ρ * ‖μ‖) ^ (P + d) := pow_le_pow_left₀ hω0.le hμ.le _
    have heq : expConvergenceRadius p ^ (P + d) = expConvergenceRadius p ^ d * expConvergenceRadius p ^ (P - 1) * expConvergenceRadius p := by
      rw [← pow_add, ← pow_succ]; congr 1; omega
    have hD : 0 < expConvergenceRadius p ^ d * expConvergenceRadius p ^ (P - 1) := mul_pos (pow_pos hω0 _) (pow_pos hω0 _)
    rw [show ‖μ‖ ^ (P + d) * (u d / (expConvergenceRadius p ^ d * expConvergenceRadius p ^ (P - 1))) * ρ ^ (P + d) =
        (ρ * ‖μ‖) ^ (P + d) * u d / (expConvergenceRadius p ^ d * expConvergenceRadius p ^ (P - 1)) by rw [mul_pow]; ring]
    rw [le_div_iff₀ hD]
    calc u d * expConvergenceRadius p * (expConvergenceRadius p ^ d * expConvergenceRadius p ^ (P - 1)) = expConvergenceRadius p ^ (P + d) * u d := by
          rw [heq]; ring
      _ ≤ (ρ * ‖μ‖) ^ (P + d) * u d := mul_le_mul_of_nonneg_right hq hd.le
  linarith

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
