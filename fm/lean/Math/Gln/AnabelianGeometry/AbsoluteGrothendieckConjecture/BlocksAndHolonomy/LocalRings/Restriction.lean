import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.BlocksAndHolonomy.BlockDefs
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.SenOperatorWeights.ThickLeafFunctions.GaussNorm

set_option autoImplicit false

namespace AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
open AbsoluteGrothendieck.T0 AbsoluteGrothendieck.HolonomyTower AbsoluteGrothendieck.OpenSubgroupModule.CoboundaryClassNorm MvPowerSeries Filter Topology
noncomputable section

variable {CC : Type} [NontriviallyNormedField CC]

theorem coeff_res_eq_ite (f : PS 1 CC) (I : Fin 2 →₀ ℕ) :
    coeff I (res f) = if I 0 = 0 then coeff I f else 0 := rfl

theorem res_powerSeries_mul (f g : PS 1 CC) : res (f * g) = res f * res g := by
  classical
  ext I
  rw [coeff_res_eq_ite, coeff_mul, coeff_mul]
  split_ifs with hI
  · refine Finset.sum_congr rfl fun q hq => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    have h1 : q.1 0 = 0 := by have := congrArg (fun J => J 0) hq; simp at this; omega
    have h2 : q.2 0 = 0 := by have := congrArg (fun J => J 0) hq; simp at this; omega
    rw [coeff_res_eq_ite, coeff_res_eq_ite, if_pos h1, if_pos h2]
  · refine (Finset.sum_eq_zero fun q hq => ?_).symm
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hq
    rw [coeff_res_eq_ite, coeff_res_eq_ite]
    have : q.1 0 ≠ 0 ∨ q.2 0 ≠ 0 := by
      by_contra hc; push Not at hc
      have := congrArg (fun J => J 0) hq; simp at this; omega
    rcases this with h | h
    · rw [if_neg h, zero_mul]
    · rw [if_neg h, mul_zero]

theorem res_powerSeries_add (f g : PS 1 CC) : res (f + g) = res f + res g := by
  ext I; rw [coeff_res_eq_ite, map_add, map_add, coeff_res_eq_ite, coeff_res_eq_ite]; split_ifs <;> simp

theorem res_powerSeries_one : res (1 : PS 1 CC) = 1 := by
  classical
  ext I; rw [coeff_res_eq_ite, coeff_one]; split_ifs with h1 h2 <;> simp_all

def resRingHom : PS 1 CC →+* PS 1 CC where
  toFun := res
  map_one' := res_powerSeries_one
  map_mul' := res_powerSeries_mul
  map_zero' := by ext I; simp [coeff_res_eq_ite]
  map_add' := res_powerSeries_add

theorem restrictionHom_apply (f : PS 1 CC) : resRingHom f = res f := rfl

theorem res_eq_zero_iff_X_dvd (f : PS 1 CC) : res f = 0 ↔ X 0 ∣ f := by
  rw [X_dvd_iff]
  constructor
  · intro h I hI
    have := congrArg (coeff I) h
    rwa [coeff_res_eq_ite, if_pos hI, LinearMap.map_zero] at this
  · intro h; ext I; rw [coeff_res_eq_ite, LinearMap.map_zero]
    by_cases hI : I 0 = 0
    · rw [if_pos hI]; exact h _ hI
    · rw [if_neg hI]

theorem res_res_eq_res (f : PS 1 CC) : res (res f) = res f := by
  ext I; rw [coeff_res_eq_ite, coeff_res_eq_ite]; split_ifs <;> rfl

theorem res_C_eq_C (c : CC) : res (C c : PS 1 CC) = C c := by
  classical
  ext I; rw [coeff_res_eq_ite, coeff_C]; split_ifs with h1 h2 <;> simp_all

theorem res_X0 : res (X 0 : PS 1 CC) = 0 := (res_eq_zero_iff_X_dvd _).2 dvd_rfl

theorem coeff_X0_mul (q : PS 1 CC) (I : Fin 2 →₀ ℕ) :
    coeff (Finsupp.single 0 1 + I) (X 0 * q) = coeff I q := by
  rw [X, coeff_add_monomial_mul, one_mul]

theorem prod_pow_single_add (r : Fin 2 → ℝ) (I : Fin 2 →₀ ℕ) :
    ∏ i, r i ^ ((Finsupp.single (0 : Fin 2) 1 + I : Fin 2 →₀ ℕ) i) = r 0 * ∏ i, r i ^ I i := by
  rw [prod_pow_multiIndex_add]; congr 1
  rw [Fin.prod_univ_two]; simp

theorem exists_eq_X_mul_add_res_le {r : Fin 2 → ℝ} (hr0 : 0 < r 0) {f : PS 1 CC} {K : ℝ} (hf : HasGaussNormLe r f K) :
    ∃ q : PS 1 CC, f = X 0 * q + res f ∧ HasGaussNormLe r q (K / r 0) := by
  obtain ⟨q, hq⟩ : X 0 ∣ f - res f := by
    rw [← res_eq_zero_iff_X_dvd, ← sub_eq_zero]
    show resRingHom (f - res f) - 0 = 0
    rw [map_sub, restrictionHom_apply, restrictionHom_apply, res_res_eq_res, sub_self, sub_zero]
  have hc : ∀ I, coeff I q = coeff (Finsupp.single 0 1 + I) f := fun I => by
    rw [← coeff_X0_mul q I, ← hq, map_sub, coeff_res_eq_ite, if_neg (by simp), sub_zero]
  have hn : ∀ I : Fin 2 →₀ ℕ, ‖coeff I q‖ * ∏ i, r i ^ I i =
      (‖coeff (Finsupp.single 0 1 + I) f‖ * ∏ i, r i ^ ((Finsupp.single (0 : Fin 2) 1 + I : Fin 2 →₀ ℕ) i)) / r 0 := fun I => by
    rw [hc, prod_pow_single_add]; field_simp
  refine ⟨q, by rw [← hq]; ring, ?_, fun I => ?_⟩
  · have h1 := hf.1
    unfold MvPowerSeries.IsRestricted at h1 ⊢
    have hinj : Function.Injective (fun I : Fin 2 →₀ ℕ => Finsupp.single 0 1 + I) :=
      fun a b h => add_left_cancel h
    have h2 := (h1.comp hinj.tendsto_cofinite).div_const (r 0)
    rw [zero_div] at h2
    refine h2.congr fun I => ?_
    simp only [Function.comp, finsupp_prod_pow_eq_prod]
    exact (hn I).symm
  · rw [hn]; exact div_le_div_of_nonneg_right (hf.2 _) hr0.le

theorem le_res_of_le {r : Fin 2 → ℝ} {f : PS 1 CC} {K : ℝ} (hK : 0 ≤ K) (hf : HasGaussNormLe r f K) : HasGaussNormLe r (res f) K := by
  have hle : ∀ I : Fin 2 →₀ ℕ, ‖coeff I (res f)‖ * ∏ i, r i ^ I i =
      if I 0 = 0 then ‖coeff I f‖ * ∏ i, r i ^ I i else 0 := fun I => by
    rw [coeff_res_eq_ite]; split_ifs <;> simp
  refine ⟨?_, fun I => ?_⟩
  · have h1 := hf.1
    unfold MvPowerSeries.IsRestricted at h1 ⊢
    rw [tendsto_zero_iff_norm_tendsto_zero] at h1 ⊢
    refine squeeze_zero (fun _ => norm_nonneg _) (fun I => ?_) h1
    simp only [finsupp_prod_pow_eq_prod, hle]
    split_ifs <;> simp <;> positivity
  · rw [hle]; split_ifs
    · exact hf.2 I
    · exact hK

end
end AbsoluteGrothendieck.HolonomyTower.MeromorphicLocalRing
