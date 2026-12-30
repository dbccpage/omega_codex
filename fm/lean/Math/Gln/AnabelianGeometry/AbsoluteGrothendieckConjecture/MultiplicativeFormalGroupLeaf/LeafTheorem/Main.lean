import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.MultiplicativeFormalGroupLeaf.LeafTheorem.ClassDecompositionTower
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.Main

namespace AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem AbsoluteGrothendieck.LeafBundles.ClassDecomposition

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]
    {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem exponentDecompositionExists_of_almostInvariant (N : leafBundle S L Y) (hW : W4Norm S)
    (hINV : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation L H) : exponentDecompositionExists N :=
  exponentDecompositionExists_of_tower N hW
    (tower_of_W N (hasWeakLevelTower_of_levelClassSumsLinear₂ N AbsoluteGrothendieck.LeafBundles.Top.top_Split hINV (exists_directImages N) hW
      (linearLevelIsDecomposition_thm N) (levelClassSumsLinear_thm N)))
    (horizontalGeneration_holds N)

theorem leafBundleDecomposes_of_almostInvariantApproximation (N : leafBundle S L Y) (hW : W4Norm S) (hD : S.sDom)
    (hINV : ∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation L H) : leafBundleDecomposes N :=
  leafBundleDecomposes_of_exponentDecompositionExists N hW hD (levelConnectionProps_thm N) (six_thm N) (fibre_bijective_of_injective N (TwoInj_thm N))
    (exponentDecompositionExists_of_almostInvariant N hW hINV)

def leafTheoremOfInvariance : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (Cp : Type) [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] (S : W4Base p Cp G) (_ : W4Norm S) (_ : S.sDom) (_ : S.taAreMonomialVariables) (L : LeafData S)
    (Y : leafFunctionData S L), (∀ H : Subgroup G, IsOpen (H : Set G) → almostInvariantApproximation L H) →
    ∀ N : leafBundle S L Y, leafBundleDecomposes N

theorem leafTheoremOfInvariance_holds : leafTheoremOfInvariance :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hW hD _ _ _ hINV N => leafBundleDecomposes_of_almostInvariantApproximation N hW hD hINV

end AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.LeafTheorem
