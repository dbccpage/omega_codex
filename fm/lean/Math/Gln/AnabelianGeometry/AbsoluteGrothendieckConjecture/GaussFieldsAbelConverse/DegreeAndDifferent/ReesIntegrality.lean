import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DegreeAndDifferent.ReesAlgebra

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial

variable {k : Type} [Field k] {g : ℕ} {L : Type} [Field L]

theorem hasDegreeAtMost_of_isIntegralElem_rees (φ : MvPolynomial (Fin g) k →+* L) (d : ℕ) (z : L)
    (h : (reesSubringMap φ).IsIntegralElem (C z * X ^ d)) : HasDegreeAtMost φ d z := by
  obtain ⟨μ, hμ, hev⟩ := h
  set N := μ.natDegree with hN
  set c : ℕ → MvPolynomial (Fin g) k :=
    fun j => ((μ.coeff j : degreeBoundReesSubring k g) : Polynomial (MvPolynomial (Fin g) k)).coeff ((N - j) * d)
    with hcdef
  set χ : Polynomial (MvPolynomial (Fin g) k) := ∑ j ∈ Finset.range (N + 1), C (c j) * X ^ j
    with hχ
  have hc : ∀ n, χ.coeff n = if n < N + 1 then c n else 0 := by
    intro n
    simp only [hχ, finsetSum_coeff, coeff_C_mul_X_pow, Finset.sum_ite_eq, Finset.mem_range]
  have hcN : c N = 1 := by
    simp only [hcdef, Nat.sub_self, zero_mul]
    rw [hN, hμ.coeff_natDegree]
    simp
  have hle : χ.natDegree ≤ N := by
    rw [natDegree_le_iff_coeff_eq_zero]
    intro M hM
    rw [hc, if_neg (by omega)]
  have hcoN : χ.coeff N = 1 := by rw [hc, if_pos (by omega), hcN]
  have hmon : χ.Monic := monic_of_natDegree_le_of_coeff_eq_one N hle hcoN
  have hnd : χ.natDegree = N :=
    le_antisymm hle (le_natDegree_of_ne_zero (by rw [hcoN]; exact one_ne_zero))
  refine ⟨χ, ⟨hmon, fun j => ?_⟩, ?_⟩
  · intro i
    rw [hnd, hc]
    split_ifs
    · exact ((mem_degreeBoundReesSubring _).1 (μ.coeff j).2) ((N - j) * d) i
    · simp
  · have h2 := congrArg (fun p => p.coeff (N * d)) hev
    rw [eval₂_eq_sum_range, finsetSum_coeff, coeff_zero] at h2
    rw [eval₂_eq_sum_range, hnd, ← h2]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [hc, if_pos hj]
    show _ = ((((μ.coeff j : degreeBoundReesSubring k g) : Polynomial (MvPolynomial (Fin g) k)).map φ) *
      (C z * X ^ d) ^ j).coeff (N * d)
    rw [coeff_map_mul_C_mul_X_pow_pow φ _ z d N j (by omega)]

theorem hasDegreeAtMost_add (φ : MvPolynomial (Fin g) k →+* L) (d : ℕ) (z z' : L) (h : HasDegreeAtMost φ d z)
    (h' : HasDegreeAtMost φ d z') : HasDegreeAtMost φ d (z + z') := by
  apply hasDegreeAtMost_of_isIntegralElem_rees
  have := RingHom.IsIntegralElem.add _ (isIntegralElem_rees_of_hasDegreeAtMost φ d z h) (isIntegralElem_rees_of_hasDegreeAtMost φ d z' h')
  rwa [← add_mul, ← C_add] at this

theorem hasDegreeAtMost_mul (φ : MvPolynomial (Fin g) k →+* L) (d e : ℕ) (z z' : L) (h : HasDegreeAtMost φ d z)
    (h' : HasDegreeAtMost φ e z') : HasDegreeAtMost φ (d + e) (z * z') := by
  apply hasDegreeAtMost_of_isIntegralElem_rees
  have := RingHom.IsIntegralElem.mul _ (isIntegralElem_rees_of_hasDegreeAtMost φ d z h) (isIntegralElem_rees_of_hasDegreeAtMost φ e z' h')
  rwa [show C z * X ^ d * (C z' * X ^ e) = C (z * z') * X ^ (d + e) by
    rw [C_mul, pow_add]; ring] at this

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
