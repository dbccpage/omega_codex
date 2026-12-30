import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.StabilityStatements

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

open AbsoluteGrothendieck.GaussFieldAbelConverse Polynomial

variable {k : Type} [Field k] {g : ℕ}

theorem degreeOf_succ_finSuccEquiv_symm_le (H : Polynomial (MvPolynomial (Fin g) k)) (i : Fin g) (B : ℕ)
    (h : ∀ j, (H.coeff j).degreeOf i ≤ B) :
    ((MvPolynomial.finSuccEquiv k g).symm H).degreeOf i.succ ≤ B := by
  rw [MvPolynomial.degreeOf_le_iff]
  intro m hm
  have h1 : Finsupp.tail m ∈ ((MvPolynomial.finSuccEquiv k g
      ((MvPolynomial.finSuccEquiv k g).symm H)).coeff (m 0)).support := by
    rw [MvPolynomial.mem_support_coeff_finSuccEquiv, Finsupp.cons_tail]; exact hm
  rw [AlgEquiv.apply_symm_apply] at h1
  have h2 := MvPolynomial.monomial_le_degreeOf i h1
  rw [Finsupp.tail_apply] at h2
  exact h2.trans (h _)

theorem degreeOf_coeff_le_degreeOf_finSuccEquiv_symm (H : Polynomial (MvPolynomial (Fin g) k)) (i : Fin g) (j : ℕ) :
    (H.coeff j).degreeOf i ≤ ((MvPolynomial.finSuccEquiv k g).symm H).degreeOf i.succ := by
  have := MvPolynomial.degreeOf_coeff_finSuccEquiv ((MvPolynomial.finSuccEquiv k g).symm H) i j
  rwa [AlgEquiv.apply_symm_apply] at this

theorem degreeOf_X_pow_eq (i : Fin g) (n : ℕ) :
    ((MvPolynomial.X i : MvPolynomial (Fin g) k) ^ n).degreeOf i = n := by
  rw [MvPolynomial.degreeOf_pow_eq _ _ _ (MvPolynomial.X_ne_zero i), MvPolynomial.degreeOf_X_self,
    mul_one]

theorem degreeOf_coeff_add_le_degreeOf_comp_scale (H : Polynomial (MvPolynomial (Fin g) k)) (i : Fin g) (d j : ℕ)
    (hj : H.coeff j ≠ 0) :
    (H.coeff j).degreeOf i + j * d ≤ ((MvPolynomial.finSuccEquiv k g).symm
      (H.comp (C ((MvPolynomial.X i) ^ d) * X))).degreeOf i.succ := by
  have h := degreeOf_coeff_le_degreeOf_finSuccEquiv_symm (H.comp (C ((MvPolynomial.X i) ^ d) * X)) i j
  rw [comp_C_mul_X_coeff, ← pow_mul, MvPolynomial.degreeOf_mul_eq hj
    (pow_ne_zero _ (MvPolynomial.X_ne_zero i)), degreeOf_X_pow_eq, mul_comm d j] at h
  exact h

theorem degreeOf_comp_scale_le (H : Polynomial (MvPolynomial (Fin g) k)) (i : Fin g) (d B : ℕ)
    (h : ∀ j, H.coeff j ≠ 0 → (H.coeff j).degreeOf i + j * d ≤ B) :
    ((MvPolynomial.finSuccEquiv k g).symm
      (H.comp (C ((MvPolynomial.X i) ^ d) * X))).degreeOf i.succ ≤ B := by
  apply degreeOf_succ_finSuccEquiv_symm_le
  intro j
  rw [comp_C_mul_X_coeff]
  by_cases hj : H.coeff j = 0
  · rw [hj, zero_mul, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
  · rw [← pow_mul, MvPolynomial.degreeOf_mul_eq hj (pow_ne_zero _ (MvPolynomial.X_ne_zero i)),
      degreeOf_X_pow_eq, mul_comm d j]
    exact h j hj

theorem degreeRule_key {d : ℕ} {χ q : Polynomial (MvPolynomial (Fin g) k)} (hχ : χ.Monic)
    (hq : q.Monic) (h : IsMonicWeightedDegreeLe d (χ * q)) : IsMonicWeightedDegreeLe d χ := by
  refine ⟨hχ, fun j => ?_⟩
  intro i
  have hM : (χ * q).natDegree = χ.natDegree + q.natDegree := hχ.natDegree_mul hq
  have hne : ∀ p : Polynomial (MvPolynomial (Fin g) k), p.Monic →
      (MvPolynomial.finSuccEquiv k g).symm (p.comp (C ((MvPolynomial.X i) ^ d) * X)) ≠ 0 := by
    intro p hp h0
    have h1 : p.comp (C ((MvPolynomial.X i) ^ d) * X) = 0 :=
      (MvPolynomial.finSuccEquiv k g).symm.injective (by rw [h0, map_zero])
    have h2 := congrArg (fun r => r.coeff p.natDegree) h1
    simp only [comp_C_mul_X_coeff, coeff_zero, hp.coeff_natDegree, one_mul] at h2
    exact pow_ne_zero _ (pow_ne_zero _ (MvPolynomial.X_ne_zero i)) h2
  have hdeg := MvPolynomial.degreeOf_mul_eq (n := i.succ) (hne χ hχ) (hne q hq)
  rw [← map_mul, ← mul_comp] at hdeg
  have hup := degreeOf_comp_scale_le (χ * q) i d ((χ * q).natDegree * d) (fun j hj => by
    have hjle := le_natDegree_of_ne_zero hj
    have := h.2 j i
    calc _ ≤ ((χ * q).natDegree - j) * d + j * d := Nat.add_le_add_right this _
      _ = _ := by rw [← add_mul, Nat.sub_add_cancel hjle])
  have hlo := degreeOf_coeff_add_le_degreeOf_comp_scale q i d q.natDegree (by rw [hq.coeff_natDegree]; exact one_ne_zero)
  rw [hq.coeff_natDegree, MvPolynomial.degreeOf_one, zero_add] at hlo
  rw [hM, add_mul] at hup
  have hχup : ((MvPolynomial.finSuccEquiv k g).symm
      (χ.comp (C ((MvPolynomial.X i) ^ d) * X))).degreeOf i.succ ≤ χ.natDegree * d := by
    linarith
  by_cases hj : χ.coeff j = 0
  · rw [hj, MvPolynomial.degreeOf_zero]; exact Nat.zero_le _
  · have := degreeOf_coeff_add_le_degreeOf_comp_scale χ i d j hj
    rw [Nat.sub_mul]
    exact Nat.le_sub_of_add_le (le_trans this hχup)

end AbsoluteGrothendieck.GaussFieldAbelConverse.DegreeAndDifferent

end
