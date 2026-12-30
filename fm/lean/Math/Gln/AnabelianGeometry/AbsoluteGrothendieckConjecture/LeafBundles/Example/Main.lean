import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.RankOneClasses
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.LeafData
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.Example.PadicComplexField

namespace AbsoluteGrothendieck.LeafBundles.LeafBundleExample

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs MvPowerSeries

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

theorem rankTwoLeafBundle_two_classes (P : discreteValuedGaloisData p Cp G) (k : ℕ) (hk : 1 ≤ k)
    (L : LeafData (rankOneBase P)) (Y : leafFunctionData (rankOneBase P) L) (T : twoClassesAnalyticData (rankOneBase P) L Y)
    (hx : T.x = (rankOneBaseClasses P k).x) :
    ∃ N : leafBundle (rankOneBase P) L Y, N.B.m = 2 ∧
      (∀ i j : Fin 2, i ≠ j → T.x i - T.x j ∉ leafClassLattice (rankOneBase P)) ∧
      ∀ (i : Fin 2) (w : Fin 2 → MvPowerSeries (Fin (rankOneBase P).g) Cp), (∀ j, j ≠ i → w j = 0) →
        (∀ j, j ≠ i → (rankTwoLeafBundle T).B.na w j = 0) ∧
        (∀ (σ : T.H) j, j ≠ i → (rankTwoLeafBundle T).B.ρ σ w j = 0) ∧
        (rankTwoLeafBundle T).B.na w i = Y.ds (w i) + C (T.x i) * w i := by
  refine ⟨rankTwoLeafBundle T, rfl, ?_, (rankTwoLeafBundle_lines T).2⟩
  rw [hx]
  exact rankOneBaseClasses_ne P k hk

theorem rankOneBase_T0 (P : discreteValuedGaloisData p Cp G) :
    (rankOneBase P).T ⊆ ((rankOneBase P).lat 0 : Set (padicRationalSpace p (rankOneBase P).h)) :=
  fun a ha => norm_le_one_of_lt_expConvergenceRadius a ((rankOneBase_gnorm P a).symm.trans_lt ha)

def rankOneBaseLeafData (P : discreteValuedGaloisData p Cp G) (L : leafTaylorData (rankOneBase P) 0) :
    LeafData (rankOneBase P) :=
  leafDataOfTaylorData (rankOneBase P) 0 (rankOneBase_T0 P) L

theorem exists_rankTwo_leafBundle_distinct_classes (P : discreteValuedGaloisData p Cp G) (hp2 : p ≠ 2) (k : ℕ) (hk : 1 ≤ k)
    (L : leafTaylorData (rankOneBase P) 0) (Y : leafFunctionData (rankOneBase P) (rankOneBaseLeafData P L))
    (T : twoClassesAnalyticData (rankOneBase P) (rankOneBaseLeafData P L) Y) (hx : T.x = (rankOneBaseClasses P k).x) :
    W4Norm (rankOneBase P) ∧ (rankOneBase P).taAreMonomialVariables ∧ (rankOneBase P).h = 1 ∧
    ∃ N : leafBundle (rankOneBase P) (rankOneBaseLeafData P L) Y, N.B.m = 2 ∧
      ∀ i j : Fin 2, i ≠ j → T.x i - T.x j ∉ leafClassLattice (rankOneBase P) := by
  obtain ⟨N, hN, hcl, _⟩ := rankTwoLeafBundle_two_classes P k hk _ Y T hx
  exact ⟨rankOneBase_normHypotheses P hp2, rankOneBase_taAreMonomialVariables P, rfl, N, hN, hcl⟩

end

end AbsoluteGrothendieck.LeafBundles.LeafBundleExample
