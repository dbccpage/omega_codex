import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial

variable {k : Type} [Field k] {g : ℕ} {L : Type} [Field L]

def degreeBoundReesSubring (k : Type) [Field k] (g : ℕ) : Subring (Polynomial (MvPolynomial (Fin g) k)) where
  carrier := {p | ∀ e, DegLe e (p.coeff e)}
  mul_mem' := by
    intro p q hp hq e i
    rw [coeff_mul]
    refine (MvPolynomial.degreeOf_sum_le _ _ _).trans (Finset.sup_le fun x hx => ?_)
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine (MvPolynomial.degreeOf_mul_le _ _ _).trans ?_
    have h1 : (p.coeff x.1).degreeOf i ≤ x.1 := hp x.1 i
    have h2 : (q.coeff x.2).degreeOf i ≤ x.2 := hq x.2 i
    omega
  one_mem' := by
    intro e i
    rw [coeff_one]
    split_ifs <;> simp
  add_mem' := by
    intro p q hp hq e i
    rw [coeff_add]
    exact (MvPolynomial.degreeOf_add_le _ _ _).trans (max_le (hp e i) (hq e i))
  zero_mem' := by
    intro e i
    simp
  neg_mem' := by
    intro p hp e i
    rw [coeff_neg, MvPolynomial.degreeOf_neg]
    exact hp e i

theorem mem_degreeBoundReesSubring (p : Polynomial (MvPolynomial (Fin g) k)) :
    p ∈ degreeBoundReesSubring k g ↔ ∀ e, DegLe e (p.coeff e) := Iff.rfl

def reesSubringMap (φ : MvPolynomial (Fin g) k →+* L) : degreeBoundReesSubring k g →+* Polynomial L :=
  (mapRingHom φ).comp (degreeBoundReesSubring k g).subtype

theorem coeff_map_mul_C_mul_X_pow_pow (φ : MvPolynomial (Fin g) k →+* L) (p : Polynomial (MvPolynomial (Fin g) k))
    (z : L) (d N j : ℕ) (hj : j ≤ N) :
    ((p.map φ) * (C z * X ^ d) ^ j).coeff (N * d) = φ (p.coeff ((N - j) * d)) * z ^ j := by
  have h1 : (p.map φ) * (C z * X ^ d) ^ j = (p.map φ * C (z ^ j)) * X ^ (j * d) := by
    rw [mul_pow, ← C_pow, ← pow_mul, mul_comm d j, mul_assoc]
  have h2 : j * d ≤ N * d := Nat.mul_le_mul_right _ hj
  rw [h1, coeff_mul_X_pow', if_pos h2, coeff_mul_C, coeff_map, Nat.sub_mul]

theorem isIntegralElem_rees_of_hasDegreeAtMost (φ : MvPolynomial (Fin g) k →+* L) (d : ℕ) (z : L) (h : HasDegreeAtMost φ d z) :
    (reesSubringMap φ).IsIntegralElem (C z * X ^ d) := by
  obtain ⟨χ, ⟨hmo, hdeg⟩, hev⟩ := h
  set μ₀ : Polynomial (Polynomial (MvPolynomial (Fin g) k)) :=
    ∑ j ∈ Finset.range (χ.natDegree + 1),
      C (C (χ.coeff j) * X ^ ((χ.natDegree - j) * d)) * X ^ j with hμ₀
  have hc : ∀ n, μ₀.coeff n = if n < χ.natDegree + 1 then
      C (χ.coeff n) * X ^ ((χ.natDegree - n) * d) else 0 := by
    intro n
    simp only [hμ₀, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  have hmon : μ₀.Monic := by
    refine monic_of_natDegree_le_of_coeff_eq_one χ.natDegree ?_ ?_
    · rw [natDegree_le_iff_coeff_eq_zero]
      intro N hN
      rw [hc, if_neg (by omega)]
    · rw [hc, if_pos (by omega), hmo.coeff_natDegree, Nat.sub_self, zero_mul, pow_zero, mul_one,
        C_1]
  have hl : μ₀ ∈ lifts (degreeBoundReesSubring k g).subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [hc]
    split_ifs
    · refine ⟨⟨C (χ.coeff n) * X ^ ((χ.natDegree - n) * d), ?_⟩, rfl⟩
      rw [mem_degreeBoundReesSubring]
      intro e i
      rw [coeff_C_mul_X_pow]
      split_ifs with he
      · rw [he]; exact hdeg n i
      · simp
    · exact ⟨0, rfl⟩
  obtain ⟨μ, hmap, -, hmμ⟩ := lifts_and_natDegree_eq_and_monic hl hmon
  refine ⟨μ, hmμ, ?_⟩
  show eval₂ ((mapRingHom φ).comp (degreeBoundReesSubring k g).subtype) _ μ = 0
  rw [← eval₂_map, hmap, hμ₀, eval₂_finsetSum]
  have hterm : ∀ j ∈ Finset.range (χ.natDegree + 1),
      eval₂ (mapRingHom φ) (C z * X ^ d) (C (C (χ.coeff j) * X ^ ((χ.natDegree - j) * d)) * X ^ j)
        = C (φ (χ.coeff j) * z ^ j) * X ^ (χ.natDegree * d) := by
    intro j hj
    rw [Finset.mem_range] at hj
    have he : (χ.natDegree - j) * d + d * j = χ.natDegree * d := by
      rw [mul_comm d j, ← add_mul, Nat.sub_add_cancel (by omega)]
    rw [eval₂_mul, eval₂_C, eval₂_X_pow, coe_mapRingHom, Polynomial.map_mul, Polynomial.map_C,
      Polynomial.map_pow, map_X, mul_pow, ← C_pow, ← pow_mul, ← he, pow_add, C_mul]
    ring
  rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← map_sum, ← eval₂_eq_sum_range, hev, C_0,
    zero_mul]

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
