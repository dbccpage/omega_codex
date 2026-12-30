import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.KummerClasses.ResidueCongruences.ProductCongruence
namespace AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
open NumberField IsDedekindDomain
noncomputable section

theorem residue_productCongruence_holds : ClassProductResidue := by
  intro K _ _ e x a c R hres hprod
  have hN := two_le_absNorm_asIdeal R
  let Mp : ℕ+ := ⟨Ideal.absNorm R.asIdeal - 1, by omega⟩
  have hMp : (Mp : ℕ) + 1 = Ideal.absNorm R.asIdeal := by simp only [Mp, PNat.mk_coe]; omega
  choose z hz using fun s => (hres s).2.2 Mp hMp
  obtain ⟨z0, hz0⟩ := hprod Mp
  have hc : ord R c = 0 := int_eq_zero_of_forall_pnat_dvd _ fun M => by
    obtain ⟨z1, h1⟩ := hprod M
    have h2 := congrArg (ord R) h1
    rw [ord_units_prod, ord_units_mul, ord_units_pow] at h2
    have h3 : ((M : ℕ) : ℤ) ∣ ∑ s, ord R ((x s).1 M) := Finset.dvd_sum fun s _ => (hres s).1 M
    rw [h2] at h3
    exact (dvd_add_left (dvd_mul_right _ _)).mp h3
  set w : Kˣ := z0 * ∏ s, z s with hw
  have hu : ∏ s, (x s).1 Mp * z s ^ (Mp : ℕ) = c * w ^ (Mp : ℕ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow, hz0, hw, mul_pow, mul_assoc]
  have hclose := valuation_prod_sub_prod_lt_one R Finset.univ
    (fun s => (((x s).1 Mp * z s ^ (Mp : ℕ) : Kˣ) : K)) a hz
  rw [← Units.coe_prod, hu] at hclose
  have hA := valuation_prod_eq_one_of_not_mem R Finset.univ a fun s => (hres s).2.1
  have h1 : R.valuation K ((c * w ^ (Mp : ℕ) : Kˣ) : K) = 1 := by
    rw [Valuation.map_eq_of_sub_lt _ (by rw [hA]; exact hclose)]; exact hA
  rw [valuation_units_eq_one_iff_ord_eq_zero, ord_units_mul, ord_units_pow, hc, zero_add] at h1
  have hw1 : R.valuation K (w : K) = 1 := by
    rw [valuation_units_eq_one_iff_ord_eq_zero]
    rcases mul_eq_zero.mp h1 with h | h
    · exact absurd h (Int.natCast_ne_zero.mpr Mp.ne_zero)
    · exact h
  have hf := valuation_fermat_pow_absNorm_sub_one_lt_one R (w : K) hw1
  have hc1 : R.valuation K (c : K) = 1 := (valuation_units_eq_one_iff_ord_eq_zero R c).mpr hc
  have e : (c : K) - ∏ s, (a s : K) = (c : K) * (1 - (w : K) ^ (Ideal.absNorm R.asIdeal - 1)) +
      (((c * w ^ (Mp : ℕ) : Kˣ) : K) - ∏ s, (a s : K)) := by
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Mp, PNat.mk_coe]; ring
  rw [e]
  refine lt_of_le_of_lt (Valuation.map_add _ _ _) (max_lt ?_ hclose)
  rw [map_mul, hc1, one_mul, Valuation.map_sub_swap]; exact hf
end
end AbsoluteGrothendieck.DegreeOnePrimeRigidity.ResidueCongruences
