import Mathlib
import Gln.AnabelianGeometry.Foundations.LFunctions.OrbitEulerProducts.Truncation

noncomputable section

namespace PadicSections
namespace G
namespace HR

open PowerSeries PowerSeriesDlog EulerProductValuationRing OrbitEulerProductCoeff WeightedZetaTruncation PermPowerOrbits
open Classical

theorem weighted_orbit_euler_product : WeightedOrbitEulerProduct := by
  intro PP Xt ph hfin Nu _ w e hE n hn hsum
  rw [euler_eq_eulKf]
  ext M
  have hF : 1 ≤ M.factorial := Nat.factorial_pos M
  set Y : Finset Xt := (hfin _ hF).toFinset with hYdef
  have hmem : ∀ x, x ∈ Y ↔ (ph ^ M.factorial) x = x := by
    intro x
    rw [hYdef, Set.Finite.mem_toFinset]
    rfl
  have hcomm : ∀ (k : ℕ) (x : Xt), (ph ^ k) (ph x) = ph ((ph ^ k) x) := by
    intro k x
    rw [← Equiv.Perm.mul_apply, ← pow_succ, pow_succ', Equiv.Perm.mul_apply]
  have hYs : ∀ x, ph x ∈ Y ↔ x ∈ Y := by
    intro x
    rw [hmem, hmem, hcomm]
    exact ph.injective.eq_iff
  have hsub : ∀ x j, 1 ≤ j → j ≤ M → (ph ^ j) x = x → x ∈ Y := by
    intro x j hj1 hjM hx
    rw [hmem]
    obtain ⟨k, hk⟩ := Nat.dvd_factorial hj1 hjM
    rw [hk]
    exact pow_mul_fixed ph j x hx k
  obtain ⟨U, hU1, hU2, hU3⟩ := exists_unit_dlog_coeff_eq_fixed_point_sum PP ph hfin Nu w e hE Y.card Y rfl hYs
  have hD : ∀ j ≤ M, coeff j (dlog (eulerFactorProdValuationRing PP n 1)) = coeff j (dlog U) := by
    intro j hj
    rcases j with _ | j
    · simp [dlog, coeff_zero_eq_constantCoeff_apply]
    · apply Subtype.val_injective
      rw [eulerFactorProdValuationRing_dlog_coeff PP n hn one_ne_zero, hU3 (j + 1) (by omega),
        if_pos ⟨by omega, one_dvd _⟩, Nat.cast_one, one_mul, Nat.div_one, hsum (j + 1) (by omega),
        ← Finset.sum_filter, ← finsum_mem_coe_finset]
      have hset : ((Y.filter fun x => (ph ^ (j + 1)) x = x : Finset Xt) : Set Xt) =
          Function.fixedPoints ⇑(ph ^ (j + 1)) := by
        ext x
        rw [Finset.coe_filter, Set.mem_ofPred_eq, Function.mem_fixedPoints, Function.IsFixedPt]
        constructor
        · rintro ⟨-, h⟩; exact h
        · intro h; exact ⟨hsub x (j + 1) (by omega) hj h, h⟩
      rw [hset]
  have hode := coeff_eq_of_coeff_dlog_eq (eulerFactorProdValuationRing PP n 1) U (constantCoeff_eulerFactorProdValuationRing PP n 1) hU1 M hD M le_rfl
  have hr : PowerSeries.map (IsLocalRing.residue PP) ((eulerFactorProdValuationRing PP n 1 : (PowerSeries PP)ˣ) : PowerSeries PP) =
      ((eulKf (uMap PP n) 1 : (PowerSeries (IsLocalRing.ResidueField PP))ˣ) :
        PowerSeries (IsLocalRing.ResidueField PP)) := by
    have h := congrArg Units.val (eulerFactorProdValuationRing_res PP n hn 1)
    rw [Units.coe_map] at h
    exact h
  rw [← hr, coeff_map, hode, ← coeff_map, hU2]
  symm
  have hdv : X ^ (M + 1) ∣ ∏ ν, weightedOrbitZeta ph (w ν) - ∏ ν, weightedOrbitZeta ph ((Y : Set Xt).indicator (w ν)) := by
    have hq : ∀ ν, Ideal.Quotient.mk (Ideal.span {(X : PowerSeries (IsLocalRing.ResidueField PP)) ^ (M + 1)})
        (weightedOrbitZeta ph (w ν)) = Ideal.Quotient.mk _ (weightedOrbitZeta ph ((Y : Set Xt).indicator (w ν))) := fun ν =>
      Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (X_pow_dvd_weightedOrbitZeta_sub_indicator ph hfin (w ν) (Y : Set Xt)
        (by simpa using hYs) M (fun x j h1 h2 h3 => Finset.mem_coe.2 (hsub x j h1 h2 h3))))
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq, map_prod, map_prod]
    exact Finset.prod_congr rfl fun ν _ => hq ν
  have h5 := X_pow_dvd_iff.mp hdv M (by omega)
  rwa [map_sub, sub_eq_zero] at h5

end HR
end G
end PadicSections
