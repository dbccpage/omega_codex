import Mathlib

noncomputable section
namespace PadicSections
namespace G
namespace PurelyInseparableDegree

open Polynomial IntermediateField

theorem finrank_eq {N L : Type} [Field N] [Field L] [Algebra N L] (p : ℕ) [hp : Fact p.Prime]
    [CharP L p] {z : L} (hz : z ^ p ∈ Set.range (algebraMap N L))
    (hzn : z ∉ Set.range (algebraMap N L)) : Module.finrank N N⟮z⟯ = p := by
  obtain ⟨a, ha⟩ := hz
  have hq : aeval z (X ^ p - C a) = 0 := by simp [ha]
  have hqm : (X ^ p - C a : N[X]).Monic := monic_X_pow_sub_C a hp.out.ne_zero
  have hint : IsIntegral N z := ⟨_, hqm, by rw [← aeval_def]; exact hq⟩
  have hdvd : minpoly N z ∣ X ^ p - C a := minpoly.dvd N z hq
  have hmap : (X ^ p - C a : N[X]).map (algebraMap N L) = (X - C z) ^ p := by
    rw [sub_pow_char, Polynomial.map_sub, Polynomial.map_pow, map_X, map_C, ha, ← C_pow]
  have hdvd2 : (minpoly N z).map (algebraMap N L) ∣ (X - C z) ^ p := by
    rw [← hmap]; exact Polynomial.map_dvd _ hdvd
  obtain ⟨i, hi, hass⟩ := (dvd_prime_pow (prime_X_sub_C z) p).1 hdvd2
  have heq : (minpoly N z).map (algebraMap N L) = (X - C z) ^ i :=
    eq_of_monic_of_associated ((minpoly.monic hint).map _) ((monic_X_sub_C z).pow i) hass
  have hdeg : (minpoly N z).natDegree = i := by
    have := congrArg natDegree heq
    rwa [natDegree_map, natDegree_pow, natDegree_X_sub_C, mul_one] at this
  have hpos : 0 < i := hdeg ▸ minpoly.natDegree_pos hint
  have hcoeff : algebraMap N L ((minpoly N z).coeff (i - 1)) = -z * (i : L) := by
    have h1 := congrArg (fun f : L[X] => f.coeff (i - 1)) heq
    simp only [coeff_map] at h1
    rw [h1, sub_eq_add_neg, ← C_neg, coeff_X_add_C_pow, Nat.choose_symm_of_eq_add (a := i - 1) (b := 1) (by omega),
      Nat.choose_one_right, show i - (i - 1) = 1 by omega, pow_one]
  have hcast : (i : L) = 0 := by
    by_contra hne
    apply hzn
    refine ⟨-(minpoly N z).coeff (i - 1) / (i : N), ?_⟩
    rw [map_div₀, map_neg, hcoeff, map_natCast]
    field_simp
  have hpi : p ∣ i := (CharP.cast_eq_zero_iff L p i).1 hcast
  have hip : i = p := le_antisymm hi (Nat.le_of_dvd hpos hpi)
  rw [IntermediateField.adjoin.finrank hint, hdeg, hip]

end PurelyInseparableDegree
end G
end PadicSections
