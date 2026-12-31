import Mathlib
import Gln.AnabelianGeometry.Foundations.OrdinaryCovers.PadicUnits.PolynomialNormBound

namespace PadicSections
namespace Z

open Polynomial

private theorem exists_norm_pow_sub_one_le_of_modByMonic_eq {K : Type} [NormedField K] [IsUltrametricDist K] (b : K)
    (hb1 : ‖b‖ = 1) (d : ℕ) (p : ℤ[X]) (hm : p.Monic) (hp : aeval b p = 0) (i j : ℕ) (hij : i < j)
    (he : ∀ k < p.natDegree, (((X ^ i %ₘ p).coeff k : ℤ) : ZMod d) = (((X ^ j %ₘ p).coeff k : ℤ) : ZMod d)) :
    ∃ n : ℕ, 1 ≤ n ∧ ‖b ^ n - 1‖ ≤ ‖(d : K)‖ := by
  set D : ℤ[X] := X ^ j %ₘ p - X ^ i %ₘ p with hDdef
  have hD : ∀ k, (d : ℤ) ∣ D.coeff k := fun k => by
    rw [hDdef, coeff_sub]
    rcases lt_or_ge k p.natDegree with hk | hk
    · exact (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ d).1 (he k hk)
    · have hdeg : p.degree ≤ (k : WithBot ℕ) := degree_le_natDegree.trans (by exact_mod_cast hk)
      rw [coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ hm).trans_le hdeg),
        coeff_eq_zero_of_degree_lt ((degree_modByMonic_lt _ hm).trans_le hdeg), sub_zero]
      exact dvd_zero _
  have hval : aeval b D = b ^ j - b ^ i := by
    rw [hDdef, map_sub, aeval_modByMonic_eq_self_of_root hp, aeval_modByMonic_eq_self_of_root hp,
      aeval_X_pow, aeval_X_pow]
  have hn := norm_aeval_le_of_dvd_coeff b hb1.le d D hD
  rw [hval] at hn
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_lt hij
  refine ⟨n + 1, by omega, ?_⟩
  have h3 : b ^ (i + n + 1) - b ^ i = b ^ i * (b ^ (n + 1) - 1) := by ring
  rw [h3, norm_mul, norm_pow, hb1, one_pow, one_mul] at hn
  exact hn

theorem exists_norm_pow_sub_one_le_of_isIntegral₂ {K : Type} [NormedField K] [IsUltrametricDist K] (b : K)
    (hb : IsIntegral ℤ b) (hb1 : ‖b‖ = 1) (d : ℕ) (hd : 1 ≤ d) :
    ∃ n : ℕ, 1 ≤ n ∧ ‖b ^ n - 1‖ ≤ ‖(d : K)‖ := by
  have : NeZero d := ⟨by omega⟩
  obtain ⟨p, hm, hp⟩ := hb
  have hp' : aeval b p = 0 := hp
  let v : ℕ → (Fin p.natDegree → ZMod d) := fun i k => (((X ^ i %ₘ p).coeff k : ℤ) : ZMod d)
  obtain ⟨i, j, hij, he⟩ := Finite.exists_ne_map_eq_of_infinite v
  have he' : ∀ k < p.natDegree, (((X ^ i %ₘ p).coeff k : ℤ) : ZMod d) =
      (((X ^ j %ₘ p).coeff k : ℤ) : ZMod d) := fun k hk => congrFun he ⟨k, hk⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact exists_norm_pow_sub_one_le_of_modByMonic_eq b hb1 d p hm hp' i j h he'
  · exact exists_norm_pow_sub_one_le_of_modByMonic_eq b hb1 d p hm hp' j i h fun k hk => (he' k hk).symm

end Z
end PadicSections
