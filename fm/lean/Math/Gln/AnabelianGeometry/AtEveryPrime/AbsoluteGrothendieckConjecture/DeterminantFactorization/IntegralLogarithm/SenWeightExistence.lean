import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.SenWeightExistence
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.IntegralLogarithm.SenWeightComparison
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.DeterminantFactorization.CocycleStatements

namespace AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
open AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SenOperatorDepthTwo.Top AbsoluteGrothendieck.MultivariableSenOperator.Stmt AbsoluteGrothendieck.DeterminantFactorization MvPowerSeries

noncomputable section
variable {p : ℕ} [Fact p.Prime]

theorem exists_senWeight_ev_cocycle_at_torsion_character_atEveryPrime (hp : 2 ≤ p) (hWa : HomWeightExistsUniqueAtEveryPrime p) (hWb : LevelWeightCoefficientsAtEveryPrime p) {h : ℕ}
    {H : Subgroup (padicInertiaSubgroup p)} {a : padicInertiaSubgroup p → Matrix (Fin h) (Fin h) ℤ_[p]} {ν : padicInertiaSubgroup p → padicIntMvPowerSeries p h}
    (hA : Act p H a) (hν : IsAugmentationAddCocycle p H a ν) {ξ : Fin h → ℂ_[p]} (hξ : Tor p ξ) :
    ∃ δ, HasSenWeight p (fun σ => ev p ξ (ν σ)) δ := by
  obtain ⟨n, hn⟩ := hξ
  obtain ⟨Gn, ω, hGo, -, hω, -, hiff⟩ := hWb hp h H a ν n hA hν
  have hw : ∀ b, ∃ w, HasSenWeight p (fun σ => padicIntToComplexPadic p (ω b σ)) w := fun b => by
    obtain ⟨⟨w, hw, -⟩, -⟩ := hWa hp Gn (fun σ => ((ω b σ : ℤ_[p]) : ℚ_[p])) hGo
      (continuous_subtype_val.comp_continuousOn (hω b).1)
      (fun σ hσ τ hτ => by rw [(hω b).2 σ hσ τ hτ, PadicInt.coe_add])
    exact ⟨w, hw⟩
  choose w hw using hw
  exact ⟨_, (hiff w hw ξ hn _).2 rfl⟩

theorem senWeightsExist_of_weight_rules_atEveryPrime (hS : SenWeightRulesAtEveryPrime p) (hWa : HomWeightExistsUniqueAtEveryPrime p) (hWb : LevelWeightCoefficientsAtEveryPrime p) : SenWeightDeterminationAtEveryPrime p := by
  classical
  intro hp h H a c ν hA hc hν
  have hH : IsOpen (H : Set (padicInertiaSubgroup p)) := hA.1
  have hc1 := hc.2.1
  have hac := isAugmentationAddCocycle_of_isL_of_mulCocycle hc hν
  obtain ⟨-, hZ, hR, hAd, -, hM, -⟩ := hS hp
  have hex : ∀ (n : ℕ) (ξ : Fin h → ℂ_[p]), (∀ i, ξ i ^ p ^ n = 1) →
      ∃ w, HasSenWeight p (fun σ => padicLogSeries p (ev p ξ (c σ))) w := by
    intro n
    induction n with
    | zero =>
      intro ξ hξ
      have h1 : ξ = 1 := funext fun i => by simpa using hξ i
      subst h1
      exact ⟨0, hR _ _ _ H hH (fun σ hσ => (log_ev_one (hc1 σ hσ)).symm) hZ⟩
    | succ n ih =>
      intro ξ hξ
      have hξp : ∀ i, (ξ ^ p) i ^ p ^ n = 1 := fun i => by
        rw [Pi.pow_apply, ← pow_mul, ← pow_succ']
        exact hξ i
      obtain ⟨w', h1⟩ := ih (ξ ^ p) hξp
      obtain ⟨δ, h2⟩ := exists_senWeight_ev_cocycle_at_torsion_character_atEveryPrime hp hWa hWb hA hac ⟨n + 1, hξ⟩
      have h3 := hM _ _ _ H hH (fun σ _ => fix_inv_p σ) h1
      refine ⟨_, hR _ _ _ H hH (fun σ hσ => ?_) (hAd _ _ _ _ h2 h3).1⟩
      rw [ev_isIntegralLogarithm_eq_atEveryPrime hp (hc1 σ hσ) (hν σ hσ) ⟨n + 1, hξ⟩]
      ring
  refine ⟨hac, ⟨fun ξ => if hT : ∃ w, HasSenWeight p (fun σ => padicLogSeries p (ev p ξ (c σ))) w then
      Classical.choose hT else 0, fun ξ hξ => ?_⟩, fun γ =>
    ⟨hasCocycleWeights_of_senW_atEveryPrime hp hS hH hc1 hν γ, senW_of_hasCocycleWeights_atEveryPrime hp hS hH hc1 hν γ⟩⟩
  obtain ⟨n, hn⟩ := hξ
  have hT := hex n ξ hn
  simp only [dif_pos hT]
  exact Classical.choose_spec hT

end

end AbsoluteGrothendieck.DeterminantFactorization.IntegralLogarithm₃
