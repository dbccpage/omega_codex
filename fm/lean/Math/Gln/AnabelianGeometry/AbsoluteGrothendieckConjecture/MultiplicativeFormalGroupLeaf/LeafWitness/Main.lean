import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.LeafFunctions

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem exists_rankTwoLeafBundle_witness (P : discreteValuedGaloisData p Cp G) (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k)
    (K : rankOneKummerData P) (T : leafSectionData P K)
    (Tw : twoClassesAnalyticData (rankOneBase P) (rankOneLeafData P K) (multiplicativeLeaf P K T))
    (hx : Tw.x = (rankOneBaseClasses P k).x) :
    W4Norm (rankOneBase P) ∧ (rankOneBase P).taAreMonomialVariables ∧ (rankOneBase P).h = 1 ∧
    ∃ N : leafBundle (rankOneBase P) (rankOneLeafData P K) (multiplicativeLeaf P K T), N.B.m = 2 ∧
      (∀ i j : Fin 2, i ≠ j → Tw.x i - Tw.x j ∉ leafClassLattice (rankOneBase P)) ∧
      ∀ (i : Fin 2) (w : Fin 2 → MvPowerSeries (Fin (rankOneBase P).g) Cp), (∀ j, j ≠ i → w j = 0) →
        (∀ j, j ≠ i → (rankTwoLeafBundle Tw).B.na w j = 0) ∧
        (∀ (σ : Tw.H) j, j ≠ i → (rankTwoLeafBundle Tw).B.ρ σ w j = 0) ∧
        (rankTwoLeafBundle Tw).B.na w i = (multiplicativeLeaf P K T).ds (w i) + C (Tw.x i) * w i :=
  ⟨rankOneBase_normHypotheses P hp2, rankOneBase_taAreMonomialVariables P, rfl, rankTwoLeafBundle_two_classes P k hk _ _ Tw hx⟩

theorem multiplicativeLeaf_nonempty (P : discreteValuedGaloisData p Cp G) (K : rankOneKummerData P) (T : leafSectionData P K) :
    Nonempty (leafFunctionData (rankOneBase P) (rankOneLeafData P K)) :=
  ⟨multiplicativeLeaf P K T⟩

end

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness
