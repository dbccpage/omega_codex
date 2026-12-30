import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFieldsAbelConverse.DimensionCount.Span

open scoped BigOperators

noncomputable section

namespace AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

open AbsoluteGrothendieck.GaussFieldAbelConverse

theorem hasDegreeAtMost_pow_expChar_pow {k L : Type} [Field k] [Field L] {g : ℕ}
    (φ : MvPolynomial (Fin g) k →+* L) (p e : ℕ) [ExpChar k p] [ExpChar L p] (d : ℕ) (z : L)
    (h : HasDegreeAtMost φ d z) : HasDegreeAtMost φ (p ^ e * d) (z ^ p ^ e) := by
  obtain ⟨χ, ⟨hmon, hdeg⟩, h0⟩ := h
  let F := iterateFrobenius (MvPolynomial (Fin g) k) p e
  refine ⟨χ.map F, ⟨hmon.map F, fun j => ?_⟩, ?_⟩
  · rw [hmon.natDegree_map, Polynomial.coeff_map]
    intro i
    have h1 := MvPolynomial.degreeOf_pow_le i (χ.coeff j) (p ^ e)
    have h2 := hdeg j i
    simp only [F, iterateFrobenius_def]
    calc MvPolynomial.degreeOf i (χ.coeff j ^ p ^ e) ≤ p ^ e * MvPolynomial.degreeOf i (χ.coeff j) :=
          h1
      _ ≤ p ^ e * ((χ.natDegree - j) * d) := Nat.mul_le_mul_left _ h2
      _ = (χ.natDegree - j) * (p ^ e * d) := Nat.mul_left_comm _ _ _
  · rw [Polynomial.eval₂_map]
    have hc : φ.comp F = (iterateFrobenius L p e).comp φ := by
      ext x <;> simp [F, iterateFrobenius_def, map_pow]
    rw [hc, ← iterateFrobenius_def (R := L) p e z, ← Polynomial.hom_eval₂, h0, map_zero]

theorem hasDegreeAtMost_of_map {k E L : Type} [Field k] [Field E] [Field L] {g : ℕ}
    (φ : MvPolynomial (Fin g) k →+* L) (ψ : MvPolynomial (Fin g) k →+* E) (ι : E →+* L)
    (hι : ι.comp ψ = φ) (d : ℕ) (y : E) (h : HasDegreeAtMost φ d (ι y)) : HasDegreeAtMost ψ d y := by
  obtain ⟨χ, hχ, h0⟩ := h
  refine ⟨χ, hχ, ι.injective ?_⟩
  rw [Polynomial.hom_eval₂, hι, h0, map_zero]

theorem eq_zero_of_sum_frobenius_pow_mul_eq_zero {k L : Type} [Field k] [Field L] [PerfectField k] {g : ℕ}
    (φ : MvPolynomial (Fin g) k →+* L) (p e : ℕ) [ExpChar k p] [ExpChar L p] {N m : ℕ}
    (z : Fin N → L)
    (hz : ∀ a : Fin N → k, ∑ i, φ (MvPolynomial.C (a i)) * z i = 0 → a = 0)
    (u : Fin m → L) (hu : isFrobeniusIndependent p e u) (c : Fin N × Fin m → k)
    (hc : ∑ x, φ (MvPolynomial.C (c x)) * (z x.1 ^ p ^ e * u x.2) = 0) : c = 0 := by
  let μ : Fin N × Fin m → k := fun x => (iterateFrobeniusEquiv k p e).symm (c x)
  have hμ : ∀ x, c x = μ x ^ p ^ e := fun x => by
    rw [← iterateFrobeniusEquiv_def, RingEquiv.apply_symm_apply]
  have h1 : ∑ j, (∑ a, φ (MvPolynomial.C (μ (a, j))) * z a) ^ p ^ e * u j = 0 := by
    rw [← hc, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_pow_char_pow, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hμ, map_pow, map_pow, mul_pow]
    ring
  have h2 := hu _ h1
  funext x
  have h3 := hz (fun a => μ (a, x.2)) (congrFun h2 x.2)
  rw [hμ, show μ x = μ (x.1, x.2) from rfl, congrFun h3 x.1]
  simp [zero_pow (pow_ne_zero _ (expChar_ne_zero k p))]

end AbsoluteGrothendieck.GaussFieldAbelConverse.DimensionCount₂

end
