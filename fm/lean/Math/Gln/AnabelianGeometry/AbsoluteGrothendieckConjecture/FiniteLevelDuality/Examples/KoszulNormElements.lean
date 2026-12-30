import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FiniteLevelDuality.Statement

namespace AbsoluteGrothendieck.DualityKoszulLatticeNorm
noncomputable section
variable (p : ℕ) [Fact p.Prime]

theorem KN_mul_KT (t k : ℕ) (i : Fin t) : KoszulNormElement p t k i * KoszulGenerator p t k i = 0 := by
  unfold KoszulNormElement KoszulGenerator
  rw [Finset.sum_mul]
  simp only [mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, ← Pi.single_add]
  rw [Finset.sum_sub_distrib, sub_eq_zero]
  exact Fintype.sum_equiv (Equiv.addRight 1) _ _ (fun j => rfl)

theorem prod_KN_mul_KT (t k : ℕ) (j : Fin t) : (∏ i, KoszulNormElement p t k i) * KoszulGenerator p t k j = 0 := by
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_right_comm, KN_mul_KT,
    zero_mul]

theorem KAug_KN (t k : ℕ) (i : Fin t) : KoszulAugmentation p t k (KoszulNormElement p t k i) = (p : 𝓞_ℂ_[p]) ^ k := by
  unfold KoszulNormElement
  rw [map_sum]
  simp only [KoszulAugmentation, AddMonoidAlgebra.lift_single, one_smul, MonoidHom.one_apply]
  rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, mul_one, Nat.cast_pow]

theorem rank_map_zero_matrix_le (t k : ℕ) (ψ : KoszulGroupRing p t k →ₐ[𝓞_ℂ_[p]] ℂ_[p]) :
    ((0 : Matrix (Fin t) (Fin t) (KoszulGroupRing p t k)).map ψ).rank ≤ 0 := by
  rw [Matrix.map_zero _ (map_zero ψ), Matrix.rank_zero]

theorem not_isUnit_prime_complexPadicInt : ¬ IsUnit (p : 𝓞_ℂ_[p]) := by
  intro h
  have h1 := (PadicComplexInt.integers p).isUnit_iff_valuation_eq_one.mp h
  rw [map_natCast, PadicComplex.valuation_p, one_div, inv_eq_one, Nat.cast_eq_one] at h1
  exact (Fact.out : p.Prime).one_lt.ne' h1

theorem koszulNormProductInstance_holds : KoszulNormProductInstance p := by
  intro t k _
  refine ⟨fun j => ?_, fun ψ => rank_map_zero_matrix_le p t k ψ, ?_⟩
  · simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, one_smul]
    exact (prod_KN_mul_KT p t k j).symm
  · rw [map_prod]
    simp only [KAug_KN, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]

theorem koszulCounterexample_holds : KoszulDivisibilityFailsAtZeroScalar p := by
  intro t k ht hk
  refine ⟨fun j => ?_, fun ψ => rank_map_zero_matrix_le p t k ψ, ?_⟩
  · simp only [Matrix.zero_apply, mul_zero, Finset.sum_const_zero, zero_smul, zero_mul]
  · simp only [pow_zero, map_one, one_pow, mul_one, mul_zero]
    intro h
    have h2 := isUnit_of_dvd_one h
    rw [isUnit_pow_iff (Nat.mul_ne_zero hk.ne' ht.ne')] at h2
    exact not_isUnit_prime_complexPadicInt p h2

end
end AbsoluteGrothendieck.DualityKoszulLatticeNorm
