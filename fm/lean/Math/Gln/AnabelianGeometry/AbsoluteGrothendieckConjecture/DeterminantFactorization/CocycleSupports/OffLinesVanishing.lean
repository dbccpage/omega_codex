import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.OffLinesExpansion
namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix
noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem sum_eq_fourier_sum_supported_on_lines {h n m : ℕ} (x : Fin n → Fin h → ℤ_[p]) (d : Fin n → (Fin 1 → ZMod (p ^ m)) → ℂ_[p])
    (ξ : Fin h → ℂ_[p]) :
    ∑ c, ∑ a, d c a * levelMonomial ξ (a 0 • vectorModPow m x c) =
      ∑ b, (∑ c, ∑ a, if a 0 • vectorModPow m x c = b then d c a else 0) * levelMonomial ξ b := by
  symm
  calc ∑ b, (∑ c, ∑ a, if a 0 • vectorModPow m x c = b then d c a else 0) * levelMonomial ξ b
      = ∑ b, ∑ c, ∑ a, (if a 0 • vectorModPow m x c = b then d c a * levelMonomial ξ b else 0) := by
        simp only [Finset.sum_mul, ite_mul, zero_mul]
    _ = ∑ c, ∑ b, ∑ a, (if a 0 • vectorModPow m x c = b then d c a * levelMonomial ξ b else 0) := Finset.sum_comm
    _ = ∑ c, ∑ a, ∑ b, (if a 0 • vectorModPow m x c = b then d c a * levelMonomial ξ b else 0) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_comm
    _ = ∑ c, ∑ a, d c a * levelMonomial ξ (a 0 • vectorModPow m x c) :=
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by
          rw [Finset.sum_ite_eq]
          simp

theorem coeff_cocycle_eq_zero_of_not_liesOnVectorLines (hp2 : p ≠ 2) (hEV : GroupRingEvaluationRules p) (hSW : SenWeightRules p) (hWa : HomWeightExistsUnique p) {h n : ℕ}
    {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {x : Fin n → Fin h → ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} {φ : Fin n → ℂ_[p] → ℂ_[p]}
    (hA : Act p H a) (hν : IsAugmentationAddCocycle p H a ν) (hW : HasCocycleWeights p ν (cuspWeightSum p x φ)) (m : ℕ)
    (b : Fin h → ZMod (p ^ m)) (hb : ¬ liesOnVectorLines m x b) : ∀ σ ∈ levelCongruenceSubgroup hA m, levelCoeff₂ m (ν σ) b = 0 := by
  have hmem := mem_congruenceSubgroup_iff_isTrivialModPow hA m
  have hWa' := fun b : Fin h → ZMod (p ^ m) =>
    hWa hp2 (levelCongruenceSubgroup hA m) (fun σ => (levelCoeff₂ m (ν σ) b : ℚ_[p])) (isOpen_congruenceSubgroup_level hA m)
      (continuous_subtype_val.comp_continuousOn
        ((continuousOn_levelCoeff hEV hν.1 m b).mono fun σ hσ => ((hmem σ).1 hσ).1))
      (fun σ hσ τ hτ => by
        rw [congrFun (co_hom hEV hA hν m hσ hτ) b, Pi.add_apply, PadicInt.coe_add])
  choose w hw using fun b => (hWa' b).1.exists
  have e0 : ∀ b : Fin h → ZMod (p ^ m), (fun σ => padicIntToComplexPadic p (levelCoeff₂ m (ν σ) b)) =
      fun σ => algebraMap ℚ_[p] ℂ_[p] (levelCoeff₂ m (ν σ) b : ℚ_[p]) :=
    fun b => funext fun σ => AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic_eq_algebraMap _
  have hw' : ∀ b, HasSenWeight p (fun σ => padicIntToComplexPadic p (levelCoeff₂ m (ν σ) b)) (w b) := fun b => by
    rw [e0 b]
    exact hw b
  choose d hd using fun c => exists_polynomial_on_rootsOfUnity (fun z => φ c z - φ c (z ^ p) / p) m
  have hwD : w = fun b => ∑ c, ∑ a : Fin 1 → ZMod (p ^ m),
      if a 0 • vectorModPow m x c = b then d c a else 0 := by
    refine coC_unique _ _ fun ξ hξ => ?_
    have h1 := senWeight_ev_eq_sum_mul_levelCharacter hp2 hSW hA.1 w hw' hξ
    have h2 := hW.2 ξ ⟨m, hξ⟩
    rw [(hSW hp2).1 _ _ _ h1 h2, ← sum_eq_fourier_sum_supported_on_lines, cuspWeightSum_lev hEV x φ hξ,
      cuspWeightSum_lev hEV x φ (pow_p_pow_pow_eq_one hξ), Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [levelCharacter_pow_prime]
    have e3 := hd c (levelMonomial ξ (vectorModPow m x c)) (levelCharacter_pow_prime_pow_eq_one hξ _)
    rw [e3]
    exact Finset.sum_congr rfl fun a _ => by rw [levelCharacter_pow_val_eq_smul hξ]
  have hw0 : w b = 0 := by
    rw [hwD]
    exact Finset.sum_eq_zero fun c _ => Finset.sum_eq_zero fun a _ =>
      if_neg fun heq => hb ⟨c, a 0, heq.symm⟩
  intro σ hσ
  have h4 := (hWa' b).2.2 (by rw [← hw0]; exact hw b) σ hσ
  exact PadicInt.ext (h4.trans PadicInt.coe_zero.symm)

end
end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
