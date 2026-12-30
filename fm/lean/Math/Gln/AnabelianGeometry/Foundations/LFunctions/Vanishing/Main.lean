import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.Vanishing.Statement
import Gln.AnabelianGeometry.Foundations.LFunctions.RootDuality.CommonExponent

noncomputable section

open scoped Classical
open Filter Topology

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

theorem van_holds : Van := by
  intro l _ ka K _ _ _ hF pi S ch hch Q _ _ hQ φ y δ hδ
  obtain ⟨s, hs⟩ := (IsPGroup.iff_card).mp hQ
  set Y := ∑ q : Q, ‖y q - y 1‖ with hYdef
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hlt := PadicLogLimitConvergence.padicAlgCl_norm_prime_lt_one₅ l
  obtain ⟨J0, hJ0⟩ : ∃ J0 : ℕ, ‖(l : PadicAlgCl l)‖ ^ J0 * Y ≤ δ := by
    have ht : Tendsto (fun n : ℕ => ‖(l : PadicAlgCl l)‖ ^ n * Y) atTop (𝓝 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (norm_nonneg _) hlt).mul_const Y
    obtain ⟨n, hn⟩ := ((tendsto_order.1 ht).2 δ hδ).exists
    exact ⟨n, hn.le⟩
  refine ⟨J0 + s, fun m hm hlm => ?_⟩
  have hfin := finite_places_notMem_deg_dvd hF S m hm
  rw [tS_eq_sum_toFinset pi S _ ch m hfin]
  obtain ⟨n, hn, hchn⟩ := hch
  refine norm_sum_le_of_forall_le_ultrametric _ _ δ hδ.le fun x hx => ?_
  obtain ⟨-, hdm⟩ := (Set.Finite.mem_toFinset hfin).mp hx
  have hd0 : x.deg ≠ 0 := by
    intro h; rw [h] at hdm; have := Nat.eq_zero_of_zero_dvd hdm; omega
  have hmk : m = x.deg * (m / x.deg) := (Nat.mul_div_cancel' hdm).symm
  have hk0 : m / x.deg ≠ 0 := by
    intro h; rw [h, mul_zero] at hmk; omega
  rw [norm_mul, norm_mul, norm_pow, norm_units_eq_one_of_pow_eq_one _ n hn (hchn _), one_pow, mul_one]
  by_cases hks : l ^ s ∣ m / x.deg
  · obtain ⟨c, hc⟩ := hks
    have h1 : φ (frX x ^ (m / x.deg)) = 1 := by
      rw [map_pow, hc, pow_mul, ← hs, pow_card_eq_one', one_pow]
    rw [h1, sub_self, norm_zero, mul_zero]; exact hδ.le
  · have hlm' : l ^ (J0 + s) ∣ x.deg * (m / x.deg) := hmk ▸ hlm
    have hdv := prime_pow_dvd_of_pow_add_dvd_mul_of_not_dvd l (Fact.out) J0 s x.deg (m / x.deg) hd0 hk0 hlm' hks
    have h1 := norm_natCast_le_norm_prime_pow_of_dvd l J0 x.deg hdv
    have h2 : ‖y (φ (frX x ^ (m / x.deg))) - y 1‖ ≤ Y :=
      Finset.single_le_sum (f := fun q => ‖y q - y 1‖) (fun _ _ => norm_nonneg _)
        (Finset.mem_univ _)
    calc _ ≤ ‖(l : PadicAlgCl l)‖ ^ J0 * Y := mul_le_mul h1 h2 (norm_nonneg _) (by positivity)
      _ ≤ δ := hJ0

end FunctionFieldLFunctionRoots
end G
end PadicSections
