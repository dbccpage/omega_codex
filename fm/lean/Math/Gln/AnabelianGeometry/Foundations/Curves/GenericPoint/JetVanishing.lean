import Mathlib
import Gln.AnabelianGeometry.Foundations.Curves.GenericPoint.DegreeJetStatements

namespace PadicSections
namespace G

open PadicSections.B

private theorem place_valuation_algebraMap_eq_one {k F : Type} [Field k] [Field F] [Algebra k F]
    (V : HPlace k F) {c : k} (hc : c ≠ 0) : V.1.valuation (algebraMap k F c) = 1 := by
  have h1 : V.1.valuation (algebraMap k F c) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 c)
  have h2 : V.1.valuation (algebraMap k F c⁻¹) ≤ 1 := (V.1.valuation_le_one_iff _).2 (V.2.1 _)
  have h3 : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc, map_one, map_one]
  by_contra hne
  have hlt : V.1.valuation (algebraMap k F c) < 1 := lt_of_le_of_ne h1 hne
  have : V.1.valuation (algebraMap k F c) * V.1.valuation (algebraMap k F c⁻¹) < 1 :=
    mul_lt_one_of_lt_of_le hlt h2
  rw [h3] at this
  exact lt_irrefl _ this

theorem jetCoefficientsVanish_holds : JetCoefficientsVanish := by
  intro k F _ _ _ _ _ Q u hu n a hv
  by_contra hall
  push Not at hall
  obtain ⟨i, hi⟩ := hall
  classical
  obtain ⟨i0, hi0, hmin⟩ := (Finset.univ.filter (fun j => a j ≠ 0)).exists_min_image
    (fun j : Fin n => (j : ℕ)) ⟨i, by simp [hi]⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hmin
  have hu0 : Q.1.valuation u ≠ 0 := Voc_unif_ne_zero Q hu
  have hu0' : 0 < Q.1.valuation u := zero_lt_iff.2 hu0
  have hu1 : Q.1.valuation u < 1 := hu.1
  have hterm : ∀ j : Fin n, a j ≠ 0 →
      Q.1.valuation (algebraMap k F (a j) * u ^ (j : ℕ)) = Q.1.valuation u ^ (j : ℕ) := by
    intro j hj
    rw [map_mul, map_pow, place_valuation_algebraMap_eq_one Q hj, one_mul]
  have hpos : 0 < Q.1.valuation u ^ (i0 : ℕ) := pow_pos hu0' _
  have hsum : Q.1.valuation (∑ j, algebraMap k F (a j) * u ^ (j : ℕ)) =
      Q.1.valuation u ^ (i0 : ℕ) := by
    rw [Valuation.map_sum_eq_of_lt _ (Finset.mem_univ i0), hterm i0 hi0]
    intro j hj
    have hji : j ≠ i0 := by simpa using hj
    rw [hterm i0 hi0]
    by_cases haj : a j = 0
    · simp [haj, hpos]
    · rw [hterm j haj]
      have hle := hmin j haj
      have hlt : (i0 : ℕ) < j := lt_of_le_of_ne hle (fun h => hji (Fin.ext h).symm)
      exact pow_lt_pow_right_of_lt_one₀ hu0' hu1 hlt
  rw [hsum] at hv
  have : Q.1.valuation u ^ n < Q.1.valuation u ^ (i0 : ℕ) :=
    pow_lt_pow_right_of_lt_one₀ hu0' hu1 i0.2
  exact absurd hv (not_le.2 this)

end G
end PadicSections
