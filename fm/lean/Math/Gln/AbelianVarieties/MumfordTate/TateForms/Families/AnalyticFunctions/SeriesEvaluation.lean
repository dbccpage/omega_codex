import Gln.AbelianVarieties.MumfordTate.TateForms.Families.AnalyticFunctions.Defs
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.Basic
import Gln.AbelianVarieties.MumfordTate.TateForms.FormalGeometry.SeriesSummation.IntegralRoots

open MvPowerSeries
noncomputable section
namespace MumfordTateTateForms.LG
variable {p n : ℕ} [Fact p.Prime]

def IntS (p n : ℕ) [Fact p.Prime] : Subring (MvPowerSeries (Fin n) ℂ_[p]) := IntegralPowerSeries₂ ℂ_[p] n
theorem mem_intS {F} : F ∈ IntS p n ↔ ∀ d, ‖coeff d F‖ ≤ 1 := Iff.rfl
theorem polynomialGrowth_of_mem_integralSeries {F} (h : F ∈ IntS p n) : HasPolynomialGrowthCoeff F := ⟨1, 0, fun d => by simpa using h d⟩
theorem C_mem_integralSeries {c : ℂ_[p]} (h : ‖c‖ ≤ 1) : C c ∈ IntS p n := fun d => by
  classical
  rw [coeff_C]; split_ifs <;> simp [h]
theorem X_mem_integralSeries₂ (i : Fin n) : X i ∈ IntS p n := fun d => by
  classical
  rw [coeff_X]; split_ifs <;> simp
theorem evalSeries_C (w : Fin n → ℂ_[p]) (c : ℂ_[p]) : evS w (C c) = c := sm_const₂ w c
def evHom {w : Fin n → ℂ_[p]} (hw : ∀ i, ‖w i‖ < 1) : IntS p n →+* ℂ_[p] where
  toFun F := evS w F.1
  map_one' := by simpa using evalSeries_C w 1
  map_mul' F G := sm_mul hw (polynomialGrowth_of_mem_integralSeries F.2) (polynomialGrowth_of_mem_integralSeries G.2)
  map_zero' := by simpa using evalSeries_C w 0
  map_add' F G := sm_add hw (polynomialGrowth_of_mem_integralSeries F.2) (polynomialGrowth_of_mem_integralSeries G.2)
theorem evalSeries_C_add_X (w : Fin n → ℂ_[p]) (c : ℂ_[p]) (i) : evS w (C c + X i) = c + w i := by
  classical
  have h1 : Summable fun d : Fin n →₀ ℕ => coeff d (C c) * ∏ i, w i ^ d i :=
    summable_of_ne_finset_zero (s := {0}) fun d hd => by rw [coeff_C, if_neg (by simpa using hd), zero_mul]
  have h2 : Summable fun d : Fin n →₀ ℕ => coeff d (X i : MvPowerSeries (Fin n) ℂ_[p]) * ∏ i, w i ^ d i :=
    summable_of_ne_finset_zero (s := {Finsupp.single i 1}) fun d hd => by rw [coeff_X, if_neg (by simpa using hd), zero_mul]
  have := h1.tsum_add h2
  simp only [evS, map_add, add_mul]
  rw [this]; exact congrArg₂ _ (sm_const₂ w c) (seriesSum_X w i)
theorem ev_near {w : Fin n → ℂ_[p]} (hw : ∀ i, ‖w i‖ < 1) {F} (hF : F ∈ IntS p n) : ‖evS w F - constantCoeff F‖ < 1 := by
  classical
  have h1 : ‖w‖ < 1 := (pi_norm_lt_iff one_pos).2 hw
  rw [evS, ((polynomialGrowth_of_mem_integralSeries hF).summable hw).tsum_eq_add_tsum_ite 0]
  simp only [coeff_zero_eq_constantCoeff_apply, Finsupp.coe_zero, Pi.zero_apply, pow_zero, Finset.prod_const_one, mul_one, add_sub_cancel_left]
  refine lt_of_le_of_lt (IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (norm_nonneg w) fun d => ?_) h1
  split_ifs with hd
  · simp
  obtain ⟨k, hk⟩ : ∃ k, d k ≠ 0 := by by_contra! h; exact hd (Finsupp.ext h)
  rw [norm_mul, norm_prod, ← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
  have a1 : ‖w k ^ d k‖ ≤ ‖w‖ := by
    rw [norm_pow]; exact (pow_le_of_le_one (norm_nonneg _) (hw k).le hk).trans (norm_le_pi_norm w k)
  have a2 : ∏ i ∈ Finset.univ.erase k, ‖w i ^ d i‖ ≤ 1 := by
    rw [← norm_prod]
    exact Finset.prod_induction _ (‖·‖ ≤ 1) (fun a b ha hb => by rw [norm_mul]; exact mul_le_one₀ ha (norm_nonneg _) hb) (by simp)
      fun i _ => by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg _) (hw i).le
  exact (mul_le_of_le_one_left (by positivity) (hF d)).trans ((mul_le_of_le_one_right (norm_nonneg _) a2).trans a1)
theorem hensel_int (F : MvPowerSeries (Fin n) ℂ_[p]) (A : Polynomial (MvPowerSeries (Fin n) ℂ_[p])) (hA : ∀ i, A.coeff i ∈ IntS p n)
    (h0 : A.eval F = 0) (h1 : ‖constantCoeff F‖ ≤ 1) (h2 : ‖constantCoeff (A.derivative.eval F)‖ = 1) : F ∈ IntS p n :=
  root_int A F hA h0 h1 h2

end MumfordTateTateForms.LG
