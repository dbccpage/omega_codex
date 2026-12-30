import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LogSubstitutionIsometryKey.SubstitutionGaussNorm

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key

open MvPowerSeries AbsoluteGrothendieck.PadicPeriodAnalysis.Defs

noncomputable section

variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K]

theorem scaledLogLeadingTerm_eq (p n : ℕ) :
    scaledLogLeadingTerm K p n = monomial (Finsupp.single 0 (p ^ (n + 1)))
      ((-1 : K) ^ (p ^ (n + 1) + 1) * (p : K) ^ n / ((p ^ (n + 1) : ℕ) : K)) := by
  ext t
  rw [coeff_scaledLogLeadingTerm, coeff_monomial]
  have : t = Finsupp.single 0 (p ^ (n + 1)) ↔ t 0 = p ^ (n + 1) := by
    constructor
    · rintro rfl; simp
    · intro h; rw [finsupp_fin_one_eq_single₅ t, h]
  simp only [this]

theorem scaledLogLeadingTerm_tate (p n : ℕ) (r : ℝ) : scaledLogLeadingTerm K p n ∈ tateAlgebraEqualRadius K 1 r := by
  rw [scaledLogLeadingTerm_eq]
  exact isRestricted_monomial _ _ _

theorem scaledLogSeries_const (p n : ℕ) : constantCoeff (scaledLogSeries K p n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledLogSeries]
  simp

theorem scaledLogLeadingTerm_const {p : ℕ} (hp : p.Prime) (n : ℕ) : constantCoeff (scaledLogLeadingTerm K p n) = 0 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_scaledLogLeadingTerm]
  have : (0 : Fin 1 →₀ ℕ) 0 ≠ p ^ (n + 1) := by
    simp only [Finsupp.coe_zero, Pi.zero_apply]
    exact (pow_pos hp.pos _).ne
  rw [if_neg this]

theorem scaledLogSeries_gauss_le_one {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (n : ℕ) : polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n) (scaledLogSeries K p n) ≤ 1 := by
  have hr := levelRadius_nonneg₂ p n
  have h := oneVarGaussNorm_add_le_max hr (scaledLogLeadingTerm_tate (K := K) p n (levelRadius p n))
    (sub_mem (scaledLogSeries_tate hp hpK n) (scaledLogLeadingTerm_tate p n (levelRadius p n)))
  rw [add_sub_cancel] at h
  refine h.trans (max_le (gauss_lead hp hpK n).le ?_)
  exact (gauss_err hp hp3 hpK n).trans (contractionBound_lt_one hp).le

theorem gaussNorm_subst_scaledLog_sub_leadingTerm_le {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (n : ℕ) (f : MvPowerSeries (Fin 1) K) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ d, ‖coeff d f‖ ≤ M) :
    polyradiusGaussNorm (fun _ : Fin 1 => levelRadius p n)
      (subst (fun _ : Fin 1 => scaledLogSeries K p n) f - subst (fun _ : Fin 1 => scaledLogLeadingTerm K p n) f)
      ≤ M * contractionBound p := by
  have hr := levelRadius_nonneg₂ p n
  refine (gauss_subst_sub hr (scaledLogSeries_tate hp hpK n) (scaledLogLeadingTerm_tate p n _)
    (scaledLogSeries_const p n) (scaledLogLeadingTerm_const hp n) (scaledLogSeries_gauss_le_one hp hp3 hpK n)
    (gauss_lead hp hpK n).le f hM hf).trans ?_
  exact mul_le_mul_of_nonneg_left (gauss_err hp hp3 hpK n) hM

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Key
