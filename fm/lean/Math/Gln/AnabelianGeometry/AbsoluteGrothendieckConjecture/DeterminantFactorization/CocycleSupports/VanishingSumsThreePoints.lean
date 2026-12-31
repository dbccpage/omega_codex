import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.VanishingSumsTwoPoints
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem E_three {n m : ℕ} (E : Fin n → ℂ_[p] → ℂ_[p]) (h1 : ∀ c, E c 1 = 0)
    (hR : ∀ z : Fin n → ℂ_[p], (∀ c, z c ^ p ^ m = 1) → ∏ c, z c = 1 → ∑ c, E c (z c) = 0)
    {c e f : Fin n} (hce : c ≠ e) (hcf : c ≠ f) (hef : e ≠ f) {z z' : ℂ_[p]} (hz : z ^ p ^ m = 1)
    (hz' : z' ^ p ^ m = 1) : E c z + E e z' + E f (z * z')⁻¹ = 0 := by
  classical
  let w : Fin n → ℂ_[p] := fun k =>
    if k = c then z else if k = e then z' else if k = f then (z * z')⁻¹ else 1
  have hw : ∀ k, w k ^ p ^ m = 1 := fun k => by
    simp only [w]
    split_ifs
    · exact hz
    · exact hz'
    · rw [inv_pow, mul_pow, hz, hz', one_mul, inv_one]
    · exact one_pow _
  have hp : ∀ k, w k = (if k = c then z else 1) * (if k = e then z' else 1) *
      (if k = f then (z * z')⁻¹ else 1) := fun k => by
    by_cases h2 : k = c
    · rw [h2]; simp [w, hce, hcf]
    · by_cases h3 : k = e
      · rw [h3]; simp [w, hce.symm, hef]
      · by_cases h4 : k = f
        · rw [h4]; simp [w, hcf.symm, hef.symm]
        · simp [w, h2, h3, h4]
  have hs : ∀ k, E k (w k) = (if k = c then E c z else 0) + (if k = e then E e z' else 0) +
      (if k = f then E f (z * z')⁻¹ else 0) := fun k => by
    by_cases h2 : k = c
    · rw [h2]; simp [w, hce, hcf]
    · by_cases h3 : k = e
      · rw [h3]; simp [w, hce.symm, hef]
      · by_cases h4 : k = f
        · rw [h4]; simp [w, hcf.symm, hef.symm]
        · simp [w, h2, h3, h4, h1]
  have e1 := hR w hw (by
    rw [Finset.prod_congr rfl fun k _ => hp k, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
      Finset.prod_ite_eq', Finset.prod_ite_eq', Finset.prod_ite_eq', if_pos (Finset.mem_univ _),
      if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
      mul_inv_cancel₀ (mul_ne_zero (ne_zero_of_pow_prime_pow_eq_one₂ hz) (ne_zero_of_pow_prime_pow_eq_one₂ hz'))])
  rw [Finset.sum_congr rfl fun k _ => hs k, Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.sum_ite_eq', Finset.sum_ite_eq', if_pos (Finset.mem_univ _),
    if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)] at e1
  exact e1

theorem apply_rootOfUnity_eq_zero_of_sum_eq_zero {n m : ℕ} (hn : 3 ≤ n) (E : Fin n → ℂ_[p] → ℂ_[p]) (h1 : ∀ c, E c 1 = 0)
    (hR : ∀ z : Fin n → ℂ_[p], (∀ c, z c ^ p ^ m = 1) → ∏ c, z c = 1 → ∑ c, E c (z c) = 0)
    (c : Fin n) {z : ℂ_[p]} (hz : z ^ p ^ m = 1) : E c z = 0 := by
  obtain ⟨e, hec, -⟩ := exists_fin_ne_ne_of_three_le hn c c
  obtain ⟨f, hfc, hfe⟩ := exists_fin_ne_ne_of_three_le hn c e
  have hlinv : ∀ {w : ℂ_[p]}, w ^ p ^ m = 1 → w⁻¹ ^ p ^ m = 1 := fun hw => by
    rw [inv_pow, hw, inv_one]
  have hlmul : ∀ {w w' : ℂ_[p]}, w ^ p ^ m = 1 → w' ^ p ^ m = 1 → (w * w') ^ p ^ m = 1 :=
    fun hw hw' => by rw [mul_pow, hw, hw', one_mul]
  have hec' : ∀ w, w ^ p ^ m = 1 → E e w = E c w := fun w hw => by
    have a1 := E_three E h1 hR (Ne.symm hec) (Ne.symm hfc) (Ne.symm hfe) hw (one_pow (p ^ m))
    have a2 := add_apply_inv_eq_zero_of_sum_eq_zero E h1 hR (Ne.symm hfe) hw
    rw [mul_one, h1, add_zero] at a1
    linear_combination a2 - a1
  have hadd : ∀ w w', w ^ p ^ m = 1 → w' ^ p ^ m = 1 → E c (w * w') = E c w + E c w' :=
    fun w w' hw hw' => by
      have a1 := E_three E h1 hR (Ne.symm hec) (Ne.symm hfc) (Ne.symm hfe) hw hw'
      have a2 := add_apply_inv_eq_zero_of_sum_eq_zero E h1 hR (Ne.symm hfc) (hlmul hw hw')
      rw [hec' _ hw'] at a1
      linear_combination a2 - a1
  have hpow : ∀ k : ℕ, E c (z ^ k) = (k : ℂ_[p]) * E c z := fun k => by
    induction k with
    | zero => rw [pow_zero, h1, Nat.cast_zero, zero_mul]
    | succ k ih =>
      rw [pow_succ, hadd _ _ (by rw [← pow_mul, mul_comm, pow_mul, hz, one_pow]) hz, ih]
      push_cast
      ring
  have e := hpow (p ^ m)
  rw [hz, h1] at e
  have hp0 : ((p ^ m : ℕ) : ℂ_[p]) ≠ 0 :=
    Nat.cast_ne_zero.2 (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)
  exact (mul_eq_zero.1 e.symm).resolve_left hp0

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
