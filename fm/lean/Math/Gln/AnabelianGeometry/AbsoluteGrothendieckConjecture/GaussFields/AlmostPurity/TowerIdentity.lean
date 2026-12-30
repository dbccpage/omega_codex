import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.GaussFields.AlmostPurity.Statement

namespace AbsoluteGrothendieck.GaussFields.AlmostPurity₂

open Polynomial Classical

theorem X_sub_C_mul_dividedPolynomial {K N : Type*} [Field K] [CommRing N] [Algebra K N] (F : K[X]) (x : N)
    (hx : aeval x F = 0) :
    (X - C x) * dividedPolynomial F x = F.map (algebraMap K N) := by
  unfold dividedPolynomial
  rw [mul_divByMonic_eq_iff_isRoot, IsRoot, ← eval₂_eq_eval_map, ← aeval_def, hx]

theorem dividedPolynomialRootIdentity_holds : dividedPolynomialRootIdentity := by
  intro K N _ _ _ _ F x y hx hy
  set G := F.map (algebraMap K N) with hG
  have hmul := X_sub_C_mul_dividedPolynomial F x hx
  have hsum : ∑ i ∈ Finset.range F.natDegree, (dividedPolynomial F x).coeff i * y ^ i =
      (dividedPolynomial F x).eval y := by
    by_cases hF : F = 0
    · subst hF
      simp [dividedPolynomial]
    · have hdeg : 0 < F.natDegree := by
        by_contra h0
        have h0' : F.natDegree = 0 := by omega
        rw [Polynomial.eq_C_of_natDegree_eq_zero h0'] at hx
        simp only [aeval_C] at hx
        have hc : F.coeff 0 ≠ 0 := by
          intro hc
          apply hF
          rw [Polynomial.eq_C_of_natDegree_eq_zero h0', hc, map_zero]
        exact hc ((algebraMap K N).injective (by rw [hx, map_zero]))
      rw [eval_eq_sum_range' (n := F.natDegree)]
      unfold dividedPolynomial
      rw [natDegree_divByMonic _ (monic_X_sub_C x), natDegree_X_sub_C,
        natDegree_map_eq_of_injective (algebraMap K N).injective]
      omega
  rw [hsum]
  split_ifs with hyx
  · subst hyx
    have h2 : (derivative ((X - C y) * dividedPolynomial F y)).eval y = (derivative G).eval y := by
      rw [hmul]
    rw [← h2, derivative_mul]
    simp
  · have := congrArg (fun P => P.eval y) hmul
    simp only [eval_mul, eval_sub, eval_X, eval_C] at this
    have hy' : G.eval y = 0 := by
      rw [hG, ← eval₂_eq_eval_map, ← aeval_def, hy]
    rw [hy'] at this
    rcases mul_eq_zero.mp this with h | h
    · exact absurd (sub_eq_zero.mp h) hyx
    · exact h

theorem dividedPolynomialGaloisIdentity_holds : dividedPolynomialGaloisIdentity := by
  intro K N _ _ _ x _ σ
  have hx : aeval x (minpoly K x) = 0 := minpoly.aeval K x
  have hσ : aeval (σ x) (minpoly K x) = 0 := by
    rw [show σ x = (σ : N →ₐ[K] N) x from rfl, aeval_algHom_apply, hx, map_zero]
  have := dividedPolynomialRootIdentity_holds K N (minpoly K x) x (σ x) hx hσ
  rw [this]

theorem dividedPolynomialCoeffMem_holds : dividedPolynomialCoeffMem := by
  intro K N _ _ _ R F x hF hx i
  have hl : F.map (algebraMap K N) ∈ lifts R.subtype := by
    rw [lifts_iff_coeff_lifts]
    intro n
    rw [coeff_map]
    exact ⟨⟨_, hF n⟩, rfl⟩
  obtain ⟨Fr, hFr⟩ := (mem_lifts _).mp hl
  have hq : (Fr /ₘ (X - C (⟨x, hx⟩ : R))).map R.subtype = dividedPolynomial F x := by
    rw [map_divByMonic _ (monic_X_sub_C _), hFr]
    unfold dividedPolynomial
    simp
  rw [← hq, coeff_map]
  exact ((Fr /ₘ (X - C (⟨x, hx⟩ : R))).coeff i).2

theorem traceIdentityTower_holds : traceIdentityTower := by
  intro K N _ _ _ R S d d' hS1 h1 h2
  obtain ⟨n, a, b, hab, hid⟩ := h1
  obtain ⟨m, a', b', hab', hid'⟩ := h2
  refine ⟨n * m, fun j => a (finProdFinEquiv.symm j).1 * a' (finProdFinEquiv.symm j).2,
    fun j => b (finProdFinEquiv.symm j).1 * b' (finProdFinEquiv.symm j).2, ?_, ?_⟩
  · intro j
    exact ⟨R.mul_mem (hab _).1 (hab' _).1, R.mul_mem (hab _).2 (hab' _).2⟩
  · intro σ _
    have e : ∑ j : Fin (n * m), a (finProdFinEquiv.symm j).1 * a' (finProdFinEquiv.symm j).2 *
        σ (b (finProdFinEquiv.symm j).1 * b' (finProdFinEquiv.symm j).2) =
        (∑ i, a i * σ (b i)) * (∑ l, a' l * σ (b' l)) := by
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
      simp only [Equiv.symm_apply_apply, map_mul]
      ring
    rw [e, hid σ trivial]
    by_cases hs : S σ
    · rw [if_pos hs, hid' σ hs]
      split_ifs <;> simp
    · have : σ ≠ 1 := fun h => hs (h ▸ hS1)
      rw [if_neg hs, if_neg this, zero_mul]

end AbsoluteGrothendieck.GaussFields.AlmostPurity₂
