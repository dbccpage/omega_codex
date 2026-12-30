import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafWitness.TaylorCompatibility

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.LeafBundles.LeafBundleExample AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.RankOneLeafWitness

theorem rankOneBase_sDom {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (P : discreteValuedGaloisData p Cp G) : (rankOneBase P).sDom := by
  intro a l
  exact Fin.elim0 l

theorem exists_rank_two_leafBundle_with_hypotheses {p : ℕ} [Fact p.Prime] (T2 : unramifiedDiscreteProps p) (hp3 : 3 ≤ p) :
    ∃ (S : W4Base p ℂ_[p] (padicInertiaSubgroup p)) (L : LeafData S) (Y : leafFunctionData S L),
      W4Norm S ∧ S.sDom ∧ S.taAreMonomialVariables ∧ S.h = 1 ∧
      ∃ N : leafBundle S L Y, N.B.m = 2 := by
  obtain ⟨hN, hT, hh, N, hm, -⟩ := witness_main T2 hp3 1 le_rfl
  exact ⟨_, _, _, hN, rankOneBase_sDom _, hT, hh, N, hm⟩

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Top
