import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.ConstantClasses.LineRestriction.Diagonal

namespace AbsoluteGrothendieck.ConstantClassPlane.Line
open AbsoluteGrothendieck.L0 Finset Filter Topology
noncomputable section

theorem diagonalSeriesHom_C {A : Type} [CommRing A] (g : PowerSeries A) : diagonalSeriesHom (PowerSeries.C g) = g := by
  ext k
  rw [coeff_diagonalSeriesHom, Finset.sum_eq_single (0, k)]
  · simp [PowerSeries.coeff_C]
  · intro q hq hne
    rw [mem_antidiagonal_iff_add_eq] at hq
    have h1 : q.1 ≠ 0 := by
      intro h0
      exact hne (Prod.ext h0 (by simp; omega))
    simp [PowerSeries.coeff_C, h1]
  · intro h
    exact absurd (by simp) h

section Map
variable {K K1 : Type} [NontriviallyNormedField K] [CharZero K] [NontriviallyNormedField K1] [CharZero K1]

def restrictToLine₂ (φ : K →+* K1) (t : K1) : IteratedPowerSeries K →+* PowerSeries K1 :=
  diagonalSeriesHom.comp (PowerSeries.map ((PowerSeries.rescale t).comp (PowerSeries.map φ)))

theorem coeff_l (φ : K →+* K1) (t : K1) (f : IteratedPowerSeries K) (k : ℕ) :
    PowerSeries.coeff k (restrictToLine₂ φ t f) = ∑ q ∈ antidiagonal k, t ^ q.2 * φ (co f q.1 q.2) := by
  simp [restrictToLine₂, coeff_diagonalSeriesHom, PowerSeries.coeff_map, PowerSeries.coeff_rescale, co]

theorem restrictToLine₂_C (φ : K →+* K1) (t : K1) (g : PowerSeries K) :
    restrictToLine₂ φ t (PowerSeries.C g) = PowerSeries.rescale t (PowerSeries.map φ g) := by
  simp [restrictToLine₂, PowerSeries.map_C, diagonalSeriesHom_C]

theorem constantCoeff_restrictToLine (φ : K →+* K1) (t : K1) (f : IteratedPowerSeries K) :
    PowerSeries.constantCoeff (restrictToLine₂ φ t f) = φ (co f 0 0) := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply, coeff_l]
  simp [Finset.Nat.antidiagonal_zero]

theorem coeff_one_restrictToLine (φ : K →+* K1) (t : K1) (f : IteratedPowerSeries K) :
    PowerSeries.coeff 1 (restrictToLine₂ φ t f) = φ (co f 1 0) + t * φ (co f 0 1) := by
  rw [coeff_l, Finset.Nat.sum_antidiagonal_succ]
  simp [Finset.Nat.antidiagonal_zero, add_comm]

theorem restrictToLine₂_io2 (φ : K →+* K1) (t : K1) (f : IteratedPowerSeries K) :
    restrictToLine₂ φ t (io2 f) = PowerSeries.rescale (-1 : K1) (restrictToLine₂ φ t f) := by
  ext k
  rw [coeff_l, PowerSeries.coeff_rescale, coeff_l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [mem_antidiagonal_iff_add_eq] at hq
  rw [planeCoeff_planeInvolution, hq]
  simp only [map_mul, map_pow, map_neg, map_one]
  ring

variable [IsUltrametricDist K] [IsUltrametricDist K1]

theorem norm_coeff_restrictToLine_le {φ : K →+* K1} (hφ : ∀ a, ‖φ a‖ = ‖a‖) {t : K1} {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ = ‖t‖ * r)
    (f : IteratedPowerSeries K) (k : ℕ) {M : ℝ} (h : ∀ i j, i + j = k → ‖co f i j‖ * r ^ i * ρ ^ j ≤ M) :
    ‖PowerSeries.coeff k (restrictToLine₂ φ t f)‖ * r ^ k ≤ M := by
  rw [coeff_l]
  obtain ⟨q, hq, hle⟩ := IsUltrametricDist.exists_norm_finsetSum_le_of_nonempty
    (⟨(0, k), by simp⟩ : (antidiagonal k).Nonempty) (fun q => t ^ q.2 * φ (co f q.1 q.2))
  rw [mem_antidiagonal_iff_add_eq] at hq
  refine (mul_le_mul_of_nonneg_right hle (pow_nonneg hr k)).trans ?_
  have := h q.1 q.2 hq
  rw [norm_mul, norm_pow, hφ, ← hq, pow_add]
  calc ‖t‖ ^ q.2 * ‖co f q.1 q.2‖ * (r ^ q.1 * r ^ q.2) = ‖co f q.1 q.2‖ * r ^ q.1 * (‖t‖ * r) ^ q.2 := by ring
    _ ≤ M := by rw [← hρ]; exact this

theorem le_norm_coeff_restrictToLine {φ : K →+* K1} {t : K1}
    (hG : ∀ (P : Polynomial K) (i : ℕ), ‖P.coeff i‖ * ‖t‖ ^ i ≤ ‖Polynomial.eval₂ φ t P‖)
    {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ = ‖t‖ * r) (f : IteratedPowerSeries K) (i j : ℕ) :
    ‖co f i j‖ * r ^ i * ρ ^ j ≤ ‖PowerSeries.coeff (i + j) (restrictToLine₂ φ t f)‖ * r ^ (i + j) := by
  classical
  let P : Polynomial K := ∑ q ∈ antidiagonal (i + j), Polynomial.monomial q.2 (co f q.1 q.2)
  have hP : P.eval₂ φ t = PowerSeries.coeff (i + j) (restrictToLine₂ φ t f) := by
    simp only [P, Polynomial.eval₂_finsetSum, Polynomial.eval₂_monomial, coeff_l]
    exact Finset.sum_congr rfl fun q _ => mul_comm _ _
  have hc : P.coeff j = co f i j := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
    rw [Finset.sum_eq_single (i, j)]
    · simp
    · intro q hq hne
      rw [mem_antidiagonal_iff_add_eq] at hq
      rw [if_neg]
      intro h2
      exact hne (Prod.ext (by omega) h2)
    · intro h
      exact absurd (by simp) h
  have h1 := hG P j
  rw [hc, hP] at h1
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hr (i + j))
  calc ‖co f i j‖ * r ^ i * ρ ^ j = ‖co f i j‖ * ‖t‖ ^ j * r ^ (i + j) := by rw [hρ, mul_pow, pow_add]; ring
    _ ≤ _ := h2

theorem convergent_restrictToLine {φ : K →+* K1} (hφ : ∀ a, ‖φ a‖ = ‖a‖) {t : K1} {r ρ : ℝ} (hr : 0 ≤ r) (hρ : ρ = ‖t‖ * r)
    {f : IteratedPowerSeries K} (hf : T2 r ρ f) : Conv r (restrictToLine₂ φ t f) := by
  rw [Conv, Metric.tendsto_atTop]
  intro ε hε
  have hev := hf.eventually (gt_mem_nhds (half_pos hε))
  rw [Filter.eventually_cofinite] at hev
  obtain ⟨N, hN⟩ := (hev.image (fun q : ℕ × ℕ => q.1 + q.2)).bddAbove
  refine ⟨N + 1, fun k hk => ?_⟩
  have hle : ‖PowerSeries.coeff k (restrictToLine₂ φ t f)‖ * r ^ k ≤ ε / 2 := by
    refine norm_coeff_restrictToLine_le hφ hr hρ f k fun i j hij => ?_
    by_contra hlt
    have hm : (i, j) ∈ {x : ℕ × ℕ | ¬ ‖co f x.1 x.2‖ * r ^ x.1 * ρ ^ x.2 < ε / 2} := by
      simp only [Set.mem_ofPred_eq]
      exact fun h' => hlt h'.le
    have := hN ⟨(i, j), hm, rfl⟩
    simp only at this
    omega
  have h0 : 0 ≤ ‖PowerSeries.coeff k (restrictToLine₂ φ t f)‖ * r ^ k := mul_nonneg (norm_nonneg _) (pow_nonneg hr k)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg h0]
  linarith

theorem gaussNorm_restrictToLine {φ : K →+* K1} (hφ : ∀ a, ‖φ a‖ = ‖a‖) {t : K1}
    (hG : ∀ (P : Polynomial K) (i : ℕ), ‖P.coeff i‖ * ‖t‖ ^ i ≤ ‖Polynomial.eval₂ φ t P‖)
    {r ρ : ℝ} (hr : 0 < r) (hρ0 : 0 < ρ) (hρ : ρ = ‖t‖ * r) {f : IteratedPowerSeries K} (hf : T2 r ρ f) :
    g1 r (restrictToLine₂ φ t f) = g2 r ρ f := by
  apply le_antisymm
  · unfold g1
    exact ciSup_le fun k => norm_coeff_restrictToLine_le hφ hr.le hρ f k fun i j _ => g2_le hr hρ0 hf i j
  · unfold g2
    exact ciSup_le fun q => (le_norm_coeff_restrictToLine hG hr.le hρ f q.1 q.2).trans (g1_le hr (convergent_restrictToLine hφ hr.le hρ hf) _)

end Map

end
end AbsoluteGrothendieck.ConstantClassPlane.Line
