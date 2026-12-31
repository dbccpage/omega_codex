import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.PadicGaloisTowers.RankOneLeafTheorem.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.AnalyticConditions.TwoClasses

namespace AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TwoAsm
open MvPowerSeries

noncomputable section

variable (p : ℕ) [Fact p.Prime]

abbrev padicComplexGaloisData : discreteValuedGaloisData p ℂ_[p] (padicInertiaSubgroup p) := galoisDataOfUnramifiedDiscrete (AbsoluteGrothendieck.PadicGaloisTowers.Top.unramifiedDiscreteProps_holds p)

abbrev multiplicativeFormalGroupData (hp3 : 3 ≤ p) : rankOneKummerData (padicComplexGaloisData p) :=
  kummerDataOfOdd (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
    (taylorSectionCompatible_of_scaledLogTaylorFormula (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p]))

abbrev multiplicativeFormalGroupLeaf (hp3 : 3 ≤ p) : leafSectionData (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3) :=
  leafSectionDataOfOdd (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p])
    (taylorSectionCompatible_of_scaledLogTaylorFormula (padicComplexGaloisData p) hp3 (scaledLogTaylorFormula_holds p ℂ_[p]))

abbrev twoLinesDistinctClasses (hp3 : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) :=
  twoClassAnalyticData (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3) (multiplicativeFormalGroupLeaf p hp3) k hk

theorem multiplicativeFormalGroupLeaf_example (hp3 : 3 ≤ p) (k : ℕ) (hk : 1 ≤ k) :
    (AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p).g = 1 ∧
    (∀ f : MvPowerSeries (Fin 1) ℂ_[p],
      (multiplicativeLeaf (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3) (multiplicativeFormalGroupLeaf p hp3)).ds f = (1 + X 0) * pderiv (R := ℂ_[p]) 0 f) ∧
    (rankTwoLeafBundle (twoLinesDistinctClasses p hp3 k hk)).B.n = 2 ∧
    (rankTwoLeafBundle (twoLinesDistinctClasses p hp3 k hk)).B.m = 2 ∧
    (∀ r, (rankTwoLeafBundle (twoLinesDistinctClasses p hp3 k hk)).B.e r = 1) ∧
    (twoLinesDistinctClasses p hp3 k hk).x = ![0, algebraMap ℚ_[p] ℂ_[p] (((p : ℚ_[p]) ^ k)⁻¹)] ∧
    (∀ i j : Fin 2, i ≠ j → (twoLinesDistinctClasses p hp3 k hk).x i - (twoLinesDistinctClasses p hp3 k hk).x j ∉
      leafClassLattice (AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p)) ∧
    (∀ (i : Fin 2) (w : Fin 2 → MvPowerSeries (Fin (AbsoluteGrothendieck.PadicGaloisTowers.Top.rankOneTateTwistBase p).g) ℂ_[p]),
      (∀ j, j ≠ i → w j = 0) →
      (∀ j, j ≠ i → (rankTwoLeafBundle (twoLinesDistinctClasses p hp3 k hk)).B.na w j = 0) ∧
      (∀ (σ : (twoLinesDistinctClasses p hp3 k hk).H) j, j ≠ i →
        (rankTwoLeafBundle (twoLinesDistinctClasses p hp3 k hk)).B.ρ σ w j = 0) ∧
      (rankTwoLeafBundle (twoLinesDistinctClasses p hp3 k hk)).B.na w i =
        (multiplicativeLeaf (padicComplexGaloisData p) (multiplicativeFormalGroupData p hp3) (multiplicativeFormalGroupLeaf p hp3)).ds (w i) +
          C ((twoLinesDistinctClasses p hp3 k hk).x i) * w i) ∧
    leafBundleDecomposes (rankTwoLeafBundle (twoLinesDistinctClasses p hp3 k hk)) := by
  have hp2 : p ≠ 2 := by omega
  obtain ⟨-, -, -, N, hm, hdist, hdiag⟩ :=
    rankTwoLeafBundle_twoClassAnalyticData_spec (padicComplexGaloisData p) hp2 k hk (multiplicativeFormalGroupData p hp3) (multiplicativeFormalGroupLeaf p hp3)
  exact ⟨rfl, fun f => AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafG.mulInvariantDerivation_apply (Cp := ℂ_[p]) f, rfl, rfl, fun _ => rfl, rfl, hdist,
    fun i w hw => hdiag i w hw, AbsoluteGrothendieck.PadicGaloisTowers.Top.leafBundleDecomposes_rankOneTateTwistBase p hp3 _ _ _⟩

end

end AbsoluteGrothendieck.SenOperatorRankOne.MultiplicativeGroupInstance
