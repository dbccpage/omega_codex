import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.HodgeTateWeights.KummerCharacters.FieldAction

namespace AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
open AbsoluteGrothendieck.L0 Polynomial
noncomputable section

theorem linearIndependent_inv_X_sub_C {K : Type} [Field K] {m : ℕ} (a : Fin m → K) (ha : Function.Injective a) :
    LinearIndependent K fun j => (algebraMap K[X] (RatFunc K) (X - C (a j)))⁻¹ := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc k
  let Q : Fin m → K[X] := fun j => ∏ i ∈ Finset.univ.erase j, (X - C (a i))
  have hne : ∀ j, algebraMap K[X] (RatFunc K) (X - C (a j)) ≠ 0 := fun j =>
    (map_ne_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).2 (X_sub_C_ne_zero _)
  have h1 : ∀ j, (algebraMap K[X] (RatFunc K) (X - C (a j)))⁻¹ *
      algebraMap K[X] (RatFunc K) (∏ i, (X - C (a i))) = algebraMap K[X] (RatFunc K) (Q j) := fun j => by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j), map_mul, ← mul_assoc, inv_mul_cancel₀ (hne j), one_mul]
  have h2 : algebraMap K[X] (RatFunc K) (∑ j, c j • Q j) = 0 := by
    have := congrArg (· * algebraMap K[X] (RatFunc K) (∏ i, (X - C (a i)))) hc
    simp only [Finset.sum_mul, smul_mul_assoc, h1, zero_mul] at this
    rw [map_sum]
    simpa [Algebra.smul_def, ← IsScalarTower.algebraMap_apply] using this
  have h3 : ∑ j, c j • Q j = 0 :=
    (map_eq_zero_iff _ (IsFractionRing.injective K[X] (RatFunc K))).1 h2
  have h4 := congrArg (eval (a k)) h3
  rw [eval_finsetSum, eval_zero, Finset.sum_eq_single k] at h4
  · rw [eval_smul, smul_eq_mul, eval_prod] at h4
    refine (mul_eq_zero.1 h4).resolve_right ?_
    rw [← ne_eq, Finset.prod_ne_zero_iff]
    intro i hi
    rw [eval_sub, eval_X, eval_C, sub_ne_zero]
    exact fun h => (Finset.ne_of_mem_erase hi) (ha h).symm
  · intro j _ hj
    rw [eval_smul, eval_prod, Finset.prod_eq_zero (i := k) (Finset.mem_erase.2 ⟨fun h => hj h.symm, Finset.mem_univ _⟩)
      (by simp), smul_zero]
  · simp

variable {p : ℕ} [Fact p.Prime] {X : R.Ctx p} {A : R.Arith X} (T : R.Pre0 A)

theorem linearIndependent_inv_x_sub_algebraMap {m : ℕ} (a : Fin m → Qb p) (ha : Function.Injective a) :
    LinearIndependent (Qb p) fun j => (T.x - algebraMap (Qb p) T.KK (a j))⁻¹ := by
  have e : ∀ j, (T.x - algebraMap (Qb p) T.KK (a j))⁻¹ = (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) T.KK)
      ((algebraMap (Qb p)[X] (RatFunc (Qb p)) (Polynomial.X - C (a j)))⁻¹) := fun j => by
    rw [map_inv₀, IsScalarTower.coe_toAlgHom', map_sub, map_sub, RatFunc.algebraMap_X, RatFunc.algebraMap_C,
      ← RatFunc.algebraMap_eq_C, ← IsScalarTower.algebraMap_apply]
    rfl
  simp only [e]
  exact (linearIndependent_inv_X_sub_C a ha).map' (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) T.KK).toLinearMap
    (LinearMap.ker_eq_bot.2 (IsScalarTower.toAlgHom (Qb p) (RatFunc (Qb p)) T.KK).toRingHom.injective)

end
end AbsoluteGrothendieck.CurveHodgeTateWeights.CurveKummerCharacters
