import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CoefficientHomomorphisms
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleSupports.CocycleCoefficients

namespace AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SenOperatorRankOne.Stmt AbsoluteGrothendieck.SenDataFromTilt.Stmt AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.FreeProPHodgeTateWeights.B AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.AbelRelationTateTwists.AbelRelation₅
  MvPowerSeries Matrix

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem co_hom_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
    (hA : Act p H a) (hν : IsAugmentationAddCocycle p H a ν) (m : ℕ) {σ τ : padicInertiaSubgroup p} (hσ : σ ∈ levelCongruenceSubgroup hA m)
    (hτ : τ ∈ levelCongruenceSubgroup hA m) : levelCoeff₂ m (ν (σ * τ)) = levelCoeff₂ m (ν σ) + levelCoeff₂ m (ν τ) := by
  have hmem := mem_congruenceSubgroup_iff_isTrivialModPow hA m
  rw [hν.2.2 σ ((hmem σ).1 hσ).1 τ ((hmem τ).1 hτ).1, levelCoeff_add_atEveryPrime hEV]
  congr 1
  exact levelCoeff_eq_of_ev_eq_sum _ _ fun ξ hξ => by rw [ev_push_fix_atEveryPrime hEV ((hmem σ).1 hσ).2 _ hξ, ev_eq_sum_levelCoeff_mul_levelMonomial _ hξ]

theorem continuousOn_levelCoeff_atEveryPrime (hEV : GroupRingEvaluationRulesAtEveryPrime p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
    (hν : Cont p H ν) (m : ℕ) (b : Fin h → ZMod (p ^ m)) :
    ContinuousOn (fun σ => levelCoeff₂ m (ν σ) b) H := by
  rw [isInducing_padicIntToComplexPadic.continuousOn_iff]
  have e1 : (padicIntToComplexPadic p ∘ fun σ => levelCoeff₂ m (ν σ) b) =
      fun σ => discreteFourierCoeff (primePowPrimitiveRoot p m) (levelTorsionValues m (primePowPrimitiveRoot p m) (ν σ)) b :=
    funext fun σ => torsionValueCoeff_spec (z_prim m) _ b
  rw [e1]
  simp only [discreteFourierCoeff]
  refine continuousOn_const.mul (continuousOn_finsetSum _ fun k _ =>
    ContinuousOn.mul ?_ continuousOn_const)
  have hc := ((hEV h).2.2 m (fun i => rootOfUnityChar (primePowPrimitiveRoot p m) (k i))
    (fun i => rootOfUnityChar_pow_N (z_prim m) (k i))).2.2.2.2.2 (padicInertiaSubgroup p) H ν hν
  exact hc.congr fun σ _ => (ev_rootOfUnityChar_eq_levelTorsionValues (z_prim m) k (ν σ)).symm

theorem exists_subgroup_fixing_levelCharacter_atEveryPrime (hp2 : 2 ≤ p) (hSW : SenWeightRulesAtEveryPrime p) (m : ℕ) : ∃ H1 : Subgroup (padicInertiaSubgroup p),
    IsOpen (H1 : Set (padicInertiaSubgroup p)) ∧ ∀ {h : ℕ} (ξ : Fin h → ℂ_[p]), (∀ i, ξ i ^ p ^ m = 1) →
      ∀ (b : Fin h → ZMod (p ^ m)), ∀ σ ∈ H1, σ • levelMonomial ξ b = levelMonomial ξ b := by
  obtain ⟨H1, hH1o, hH1⟩ := (hSW hp2).2.2.2.2.2.2.1 m 0
  refine ⟨H1, hH1o, fun ξ hξ b σ hσ => (hH1 σ hσ).2.2 _ ?_⟩
  unfold levelMonomial
  rw [← Finset.prod_pow]
  exact Finset.prod_eq_one fun i _ => by rw [← pow_mul, mul_comm, pow_mul, hξ i, one_pow]

theorem senWeight_ev_eq_sum_mul_levelCharacter_atEveryPrime (hp2 : 2 ≤ p) (hSW : SenWeightRulesAtEveryPrime p) {h : ℕ} {H : Subgroup (padicInertiaSubgroup p)}
    (hH : IsOpen (H : Set (padicInertiaSubgroup p))) {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h} {m : ℕ}
    (w : (Fin h → ZMod (p ^ m)) → ℂ_[p]) (hw : ∀ b, HasSenWeight p (fun σ => padicIntToComplexPadic p (levelCoeff₂ m (ν σ) b)) (w b))
    {ξ : Fin h → ℂ_[p]} (hξ : ∀ i, ξ i ^ p ^ m = 1) :
    HasSenWeight p (fun σ => ev p ξ (ν σ)) (∑ b, w b * levelMonomial ξ b) := by
  obtain ⟨-, -, hcongr, -, hsum, hscal, -, -⟩ := hSW hp2
  obtain ⟨H1, hH1o, hH1⟩ := exists_subgroup_fixing_levelCharacter_atEveryPrime hp2 hSW m
  have h1 : HasSenWeight p (fun σ => ∑ b, levelMonomial ξ b * padicIntToComplexPadic p (levelCoeff₂ m (ν σ) b)) (∑ b, levelMonomial ξ b * w b) :=
    hsum _ Finset.univ (fun b σ => levelMonomial ξ b * padicIntToComplexPadic p (levelCoeff₂ m (ν σ) b))
      (fun b => levelMonomial ξ b * w b) (fun b _ => hscal _ _ _ H1 hH1o (hH1 ξ hξ b) (hw b))
  have e2 : (∑ b, levelMonomial ξ b * w b) = ∑ b, w b * levelMonomial ξ b :=
    Finset.sum_congr rfl fun b _ => mul_comm _ _
  rw [e2] at h1
  exact hcongr _ _ _ H hH (fun σ _ => by
    rw [ev_eq_sum_levelCoeff_mul_levelMonomial (ν σ) hξ]
    exact Finset.sum_congr rfl fun b _ => mul_comm _ _) h1

end

end AbsoluteGrothendieck.DeterminantFactorization.CocycleSupports
