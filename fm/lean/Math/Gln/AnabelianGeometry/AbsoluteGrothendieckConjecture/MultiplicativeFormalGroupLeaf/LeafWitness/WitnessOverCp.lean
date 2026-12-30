import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.AnalyticConditions.TwoClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.GaloisActionOnCp.DiscreteNorm

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.TwoAsm MvPowerSeries

variable {p : ℕ} [Fact p.Prime]

theorem twoClassAnalyticData_sub_not_mem_leafClassLattice (T2 : unramifiedDiscreteProps p) (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k)
    (K : rankOneKummerData (galoisDataOfUnramifiedDiscrete T2)) (T : leafSectionData (galoisDataOfUnramifiedDiscrete T2) K) :
    W4Norm (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) ∧ (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).taAreMonomialVariables ∧
      (rankOneBase (galoisDataOfUnramifiedDiscrete T2)).h = 1 ∧
      ∃ N : leafBundle (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) (rankOneLeafData (galoisDataOfUnramifiedDiscrete T2) K)
          (multiplicativeLeaf (galoisDataOfUnramifiedDiscrete T2) K T), N.B.m = 2 ∧
        ∀ i j : Fin 2, i ≠ j → (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) K T k hk).x i -
          (twoClassAnalyticData (galoisDataOfUnramifiedDiscrete T2) K T k hk).x j ∉ leafClassLattice (rankOneBase (galoisDataOfUnramifiedDiscrete T2)) := by
  obtain ⟨h1, h2, h3, N, hN, hcl, _⟩ := rankTwoLeafBundle_twoClassAnalyticData_spec (galoisDataOfUnramifiedDiscrete T2) hp2 k hk K T
  exact ⟨h1, h2, h3, N, hN, hcl⟩

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
