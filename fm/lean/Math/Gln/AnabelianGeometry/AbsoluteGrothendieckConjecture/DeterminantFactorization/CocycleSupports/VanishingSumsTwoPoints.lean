import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Lines
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_character_of_prod_rootsOfUnity_eq_one {h n m : ℕ} {x : Fin n → Fin h → ℤ_[p]} (hS : SpansSummandWithSumRelation p x) (hn : 0 < n)
    (z : Fin n → ℂ_[p]) (hz : ∀ c, z c ^ p ^ m = 1) (hprod : ∏ c, z c = 1) :
    ∃ ξ : Fin h → ℂ_[p], (∀ i, ξ i ^ p ^ m = 1) ∧ ∀ c, levelMonomial ξ (vectorModPow m x c) = z c := by
  have hζ := z_prim (p := p) m
  have ht : ∀ c, ∃ t : ℕ, primePowPrimitiveRoot p m ^ t = z c := fun c => by
    obtain ⟨t, -, ht⟩ := hζ.eq_pow_of_pow_eq_one (hz c)
    exact ⟨t, ht⟩
  choose t ht using ht
  have hdvd : p ^ m ∣ ∑ c, t c := by
    rw [← hζ.pow_eq_one_iff_dvd, ← Finset.prod_pow_eq_pow_sum]
    simp only [ht]
    exact hprod
  let c0 : Fin n := ⟨0, hn⟩
  let t' : Fin n → ℤ_[p] := fun c => (t c : ℤ_[p]) - if c = c0 then ((∑ c, t c : ℕ) : ℤ_[p]) else 0
  have hsum : ∑ c, t' c = 0 := by
    simp only [t', Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [Nat.cast_sum, sub_self]
  obtain ⟨l, hl⟩ := hS.2 t' hsum
  refine ⟨fun i => rootOfUnityChar (primePowPrimitiveRoot p m) (PadicInt.toZModPow m (l i)),
    fun i => rootOfUnityChar_pow_N hζ _, fun c => ?_⟩
  show ∏ i, rootOfUnityChar (primePowPrimitiveRoot p m) (PadicInt.toZModPow m (l i)) ^ (vectorModPow m x c i).val = z c
  rw [prod_rootOfUnityChar_pow_eq_dotProduct hζ]
  have e0 : vectorModPow m x c ⬝ᵥ (fun i => PadicInt.toZModPow m (l i)) =
      PadicInt.toZModPow m (l ⬝ᵥ x c) := by
    rw [dotProduct_comm]
    simp only [vectorModPow, dotProduct, map_sum, map_mul]
  have e1 : vectorModPow m x c ⬝ᵥ (fun i => PadicInt.toZModPow m (l i)) = ((t c : ℕ) : ZMod (p ^ m)) := by
    rw [e0, hl c]
    by_cases hc : c = c0
    · simp only [t', if_pos hc, map_sub, map_natCast]
      rw [(ZMod.natCast_eq_zero_iff _ _).2 hdvd, sub_zero]
    · simp only [t', if_neg hc, map_sub, map_natCast, map_zero, sub_zero]
  rw [e1, ← ht c]
  unfold rootOfUnityChar
  rw [ZMod.val_natCast, rootOfUnity_pow_mod_prime_pow hζ]

theorem ne_zero_of_pow_prime_pow_eq_one₂ {z : ℂ_[p]} {m : ℕ} (hz : z ^ p ^ m = 1) : z ≠ 0 := by
  intro h0
  rw [h0, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at hz
  exact zero_ne_one hz

theorem add_apply_inv_eq_zero_of_sum_eq_zero {n m : ℕ} (E : Fin n → ℂ_[p] → ℂ_[p]) (h1 : ∀ c, E c 1 = 0)
    (hR : ∀ z : Fin n → ℂ_[p], (∀ c, z c ^ p ^ m = 1) → ∏ c, z c = 1 → ∑ c, E c (z c) = 0)
    {c e : Fin n} (hce : c ≠ e) {z : ℂ_[p]} (hz : z ^ p ^ m = 1) : E c z + E e z⁻¹ = 0 := by
  classical
  let w : Fin n → ℂ_[p] := fun k => if k = c then z else if k = e then z⁻¹ else 1
  have hw : ∀ k, w k ^ p ^ m = 1 := fun k => by
    simp only [w]
    split_ifs
    · exact hz
    · rw [inv_pow, hz, inv_one]
    · exact one_pow _
  have hp : ∀ k, w k = (if k = c then z else 1) * (if k = e then z⁻¹ else 1) := fun k => by
    simp only [w]
    by_cases h1 : k = c
    · rw [if_pos h1, if_pos h1, if_neg (h1 ▸ hce), mul_one]
    · rw [if_neg h1, if_neg h1, one_mul]
  have hs : ∀ k, E k (w k) = (if k = c then E c z else 0) + (if k = e then E e z⁻¹ else 0) :=
    fun k => by
      simp only [w]
      by_cases h2 : k = c
      · subst h2
        rw [if_pos rfl, if_pos rfl, if_neg hce, add_zero]
      · by_cases h3 : k = e
        · subst h3
          rw [if_neg h2, if_pos rfl, if_neg h2, if_pos rfl, zero_add]
        · rw [if_neg h2, if_neg h3, if_neg h2, if_neg h3, h1, add_zero]
  have e1 := hR w hw (by
    rw [Finset.prod_congr rfl fun k _ => hp k, Finset.prod_mul_distrib, Finset.prod_ite_eq',
      Finset.prod_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _),
      mul_inv_cancel₀ (ne_zero_of_pow_prime_pow_eq_one₂ hz)])
  rw [Finset.sum_congr rfl fun k _ => hs k, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq', if_pos (Finset.mem_univ _), if_pos (Finset.mem_univ _)] at e1
  exact e1

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
