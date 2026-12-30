import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.ElementarySymmetricMultisets

open Complex Polynomial
open scoped Classical ComplexConjugate

noncomputable section
namespace GeneralLinearForms.Proofs₂.ElementarySymmetricExistence
open GeneralLinearForms.IwahoriForms GeneralLinearForms.SatakeSystemBackground

theorem main : ExistsMultisetWithEsymm := by
  intro m e he
  set r : ℂ[X] := ∑ k : Fin m, C ((-1) ^ (m - (k : ℕ)) * e (m - (k : ℕ))) * X ^ (k : ℕ) with hr
  have hdeg : r.degree < m := Polynomial.degree_sum_fin_lt _
  set p : ℂ[X] := X ^ m + r with hp
  have hmon : p.Monic := Polynomial.monic_X_pow_add hdeg
  have hnat : p.natDegree = m := by
    rw [hp, Polynomial.natDegree_add_eq_left_of_degree_lt (by rw [Polynomial.degree_X_pow]; exact hdeg), Polynomial.natDegree_X_pow]
  have hcard : Multiset.card p.roots = p.natDegree := IsAlgClosed.card_roots_eq_natDegree
  refine ⟨p.roots, by rw [hcard, hnat], fun i hi => ?_⟩
  rcases Nat.eq_zero_or_pos i with rfl | hpos
  · rw [he]; simp [Multiset.esymm]
  have hk : m - i < m := by omega
  have h1 := Polynomial.coeff_eq_esymm_roots_of_card hcard (k := m - i) (by rw [hnat]; omega)
  rw [hmon.leadingCoeff, one_mul, hnat, show m - (m - i) = i by omega] at h1
  have h2 : p.coeff (m - i) = (-1) ^ i * e i := by
    rw [hp, Polynomial.coeff_add, Polynomial.coeff_X_pow, if_neg (by omega), zero_add, hr, Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single (⟨m - i, hk⟩ : Fin m)]
    · simp only [if_true]; rw [show m - (m - i) = i by omega]
    · intro b _ hb
      rw [if_neg]
      intro h; exact hb (Fin.ext h.symm)
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h2] at h1
  exact (mul_left_cancel₀ (pow_ne_zero i (by norm_num : (-1 : ℂ) ≠ 0)) h1).symm

end GeneralLinearForms.Proofs₂.ElementarySymmetricExistence
