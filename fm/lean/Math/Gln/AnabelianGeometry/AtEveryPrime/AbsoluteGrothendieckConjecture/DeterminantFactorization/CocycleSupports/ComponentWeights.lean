import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.ComponentWeights
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CoefficientHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.Lines

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
set_option backward.isDefEq.respectTransparency false
variable {p : ℕ} [Fact p.Prime]

theorem exists_hasSenWeight_eval_cocycle_atEveryPrime (hp2 : 2 ≤ p) (hEV : GroupRingEvaluationRulesAtEveryPrime p) (hSW : SenWeightRulesAtEveryPrime p) (hWa : HomWeightExistsUniqueAtEveryPrime p) {h : ℕ}
    {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} (hA : Act p H a) (hν : IsAugmentationAddCocycle p H a ν) {m : ℕ} {ξ : Fin h → ℂ_[p]}
    (hξ : ∀ i, ξ i ^ p ^ m = 1) : ∃ δ, HasSenWeight p (fun σ => ev p ξ (ν σ)) δ := by
  have hmem := mem_congruenceSubgroup_iff_isTrivialModPow hA m
  have hWa' := fun b : Fin h → ZMod (p ^ m) =>
    hWa hp2 (levelCongruenceSubgroup hA m) (fun σ => (levelCoeff₂ m (ν σ) b : ℚ_[p])) (isOpen_congruenceSubgroup_level hA m)
      (continuous_subtype_val.comp_continuousOn
        ((continuousOn_levelCoeff_atEveryPrime hEV hν.1 m b).mono fun σ hσ => ((hmem σ).1 hσ).1))
      (fun σ hσ τ hτ => by
        rw [congrFun (co_hom_atEveryPrime hEV hA hν m hσ hτ) b, Pi.add_apply, PadicInt.coe_add])
  choose w hw using fun b => (hWa' b).1.exists
  have hw' : ∀ b, HasSenWeight p (fun σ => padicIntToComplexPadic p (levelCoeff₂ m (ν σ) b)) (w b) := fun b => by
    have e0 : (fun σ => padicIntToComplexPadic p (levelCoeff₂ m (ν σ) b)) =
        fun σ => algebraMap ℚ_[p] ℂ_[p] (levelCoeff₂ m (ν σ) b : ℚ_[p]) :=
      funext fun σ => AbsoluteGrothendieck.SenOperatorDepthTwo.Top.padicIntToComplexPadic_eq_algebraMap _
    rw [e0]
    exact hw b
  exact ⟨_, senWeight_ev_eq_sum_mul_levelCharacter_atEveryPrime hp2 hSW hA.1 w hw' hξ⟩

theorem cocycle_components_hasCocycleWeights_atEveryPrime (hp2 : 2 ≤ p) (hEV : GroupRingEvaluationRulesAtEveryPrime p) (hSW : SenWeightRulesAtEveryPrime p) (hWa : HomWeightExistsUniqueAtEveryPrime p) {h n : ℕ}
    {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]}
    {x : Fin n → Fin h → ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} {φ : Fin n → ℂ_[p] → ℂ_[p]}
    {μ : padicIntMvPowerSeries p h} {νc : Fin n → padicInertiaSubgroup p → padicIntMvPowerSeries p 1} (hn : 3 ≤ n) (hA : Act p H a)
    (hx : Cusps p H a x) (hφ1 : ∀ e, φ e 1 = 0) (hW : HasCocycleWeights p ν (cuspWeightSum p x φ))
    (hνc : ∀ c, IsAugmentationAddCocycle p H (tw p 1) (νc c))
    (hdec : ∀ σ ∈ H, ν σ = ∑ c, push p ![x c] (νc c σ) + (push p (a σ) μ - μ)) :
    ∀ c, HasCocycleWeights p (νc c) fun ξ => φ c (ξ 0) := by
  classical
  have hA1 := AbsoluteGrothendieck.DeterminantFactorization.TelescopingFactorization.act_tw_of_isOpen (p := p) 1 hA.1
  have hex : ∀ c (z : ℂ_[p]), (∃ m, z ^ p ^ m = 1) → ∃ δ, HasSenWeight p (fun σ => ev p ![z] (νc c σ)) δ :=
    fun c z ⟨m, hz⟩ => exists_hasSenWeight_eval_cocycle_atEveryPrime hp2 hEV hSW hWa hA1 (hνc c) (m := m) (ξ := ![z])
      (fun i => by rw [Fin.fin_one_eq_zero i]; simpa using hz)
  let D : Fin n → ℂ_[p] → ℂ_[p] := fun c z =>
    if hz : ∃ m, z ^ p ^ m = 1 then Classical.choose (hex c z hz) else 0
  have hD : ∀ c z (hz : ∃ m, z ^ p ^ m = 1), HasSenWeight p (fun σ => ev p ![z] (νc c σ)) (D c z) :=
    fun c z hz => by
      simp only [D, dif_pos hz]
      exact Classical.choose_spec (hex c z hz)
  let E : Fin n → ℂ_[p] → ℂ_[p] := fun c z => D c z - (φ c z - φ c (z ^ p) / p)
  have hE1 : ∀ c, E c 1 = 0 := fun c => by
    have h0 : HasSenWeight p (fun σ => ev p ![1] (νc c σ)) 0 := by
      refine (hSW hp2).2.2.1 (fun _ => 0) _ 0 H hA.1 (fun σ hσ => ?_) (hSW hp2).2.1
      have e1 : (![1] : Fin 1 → ℂ_[p]) = 1 := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
      show (0 : ℂ_[p]) = ev p ![1] (νc c σ)
      rw [e1, (hEV 1).1, (hνc c).2.1 σ hσ]
      exact (map_zero (rankOneBaseCp p).ι).symm
    have e2 := (hSW hp2).1 _ _ _ (hD c 1 ⟨0, by simp⟩) h0
    simp only [E, e2, one_pow, hφ1, zero_div, sub_self]
  have hR : ∀ m (z : Fin n → ℂ_[p]), (∀ c, z c ^ p ^ m = 1) → ∏ c, z c = 1 →
      ∑ c, E c (z c) = 0 := by
    intro m z hz hprod
    obtain ⟨ξ, hξ, hξz⟩ := exists_character_of_prod_rootsOfUnity_eq_one hx.1 (by omega) z hz hprod
    have hsumD : HasSenWeight p (fun σ => ∑ c, ev p ![z c] (νc c σ)) (∑ c, D c (z c)) :=
      (hSW hp2).2.2.2.2.1 _ Finset.univ (fun c σ => ev p ![z c] (νc c σ)) (fun c => D c (z c))
        (fun c _ => hD c (z c) ⟨m, hz c⟩)
    have hsumν : HasSenWeight p (fun σ => ∑ c, ev p ![z c] (νc c σ))
        (cuspWeightSum p x φ ξ - cuspWeightSum p x φ (ξ ^ p) / p) := by
      refine (hSW hp2).2.2.1 _ _ _ (levelCongruenceSubgroup hA m) (isOpen_congruenceSubgroup_level hA m) (fun σ hσ => ?_) (hW.2 ξ ⟨m, hξ⟩)
      have hσH := (mem_congruenceSubgroup_iff_isTrivialModPow hA m σ).1 hσ
      show ev p ξ (ν σ) = ∑ c, ev p ![z c] (νc c σ)
      rw [hdec σ hσH.1, ev_add_of_pow_eq_one_atEveryPrime hEV hξ, ev_sub_of_pow_eq_one_atEveryPrime hEV hξ, ev_push_fix_atEveryPrime hEV hσH.2 _ hξ, sub_self,
        add_zero]
      obtain ⟨E', hE', -, -⟩ := ((hEV h).2.2 m ξ hξ).1
      rw [← hE', map_sum]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [hE', ev_push_row_eq_ev_levelMonomial_atEveryPrime hEV hξ, ← hξz c]
      rfl
    have e1 := (hSW hp2).1 _ _ _ hsumD hsumν
    rw [cuspWeightSum_lev_atEveryPrime hEV x φ hξ, cuspWeightSum_lev_atEveryPrime hEV x φ (pow_p_pow_pow_eq_one hξ), Finset.sum_div,
      ← Finset.sum_sub_distrib] at e1
    simp only [levelCharacter_pow_prime, hξz] at e1
    have e2 : ∑ c, E c (z c) = ∑ c, D c (z c) - ∑ c, (φ c (z c) - φ c (z c ^ p) / p) := by
      simp only [E]
      rw [Finset.sum_sub_distrib]
    rw [e2, e1, sub_self]
  have hE0 : ∀ c z, (∃ m, z ^ p ^ m = 1) → E c z = 0 :=
    fun c z ⟨m, hz⟩ => apply_rootOfUnity_eq_zero_of_sum_eq_zero hn E hE1 (hR m) c hz
  intro c
  refine ⟨by simp [hφ1], fun ζ hζ => ?_⟩
  obtain ⟨m, hm⟩ := hζ
  have hz : ζ 0 ^ p ^ m = 1 := hm 0
  have e1 : ζ = ![ζ 0] := funext fun i => by rw [Fin.fin_one_eq_zero i]; rfl
  have e3 : D c (ζ 0) = φ c (ζ 0) - φ c (ζ 0 ^ p) / p := sub_eq_zero.1 (hE0 c (ζ 0) ⟨m, hz⟩)
  have hs := hD c (ζ 0) ⟨m, hz⟩
  rw [e3, ← e1] at hs
  have e4 : (ζ ^ p) 0 = ζ 0 ^ p := Pi.pow_apply ζ p 0
  show HasSenWeight p (fun σ => ev p ζ (νc c σ)) (φ c (ζ 0) - φ c ((ζ ^ p) 0) / p)
  rw [e4]
  exact hs

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
