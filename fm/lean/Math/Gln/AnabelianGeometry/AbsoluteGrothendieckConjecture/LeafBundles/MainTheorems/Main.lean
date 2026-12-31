import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.Invariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.Splitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.MainTheorems.DecompositionFromSplitting
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.RadiusChange.FirstVariable.Main
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.FromSplittingInvariance
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.DirectImage.Existence

namespace AbsoluteGrothendieck.LeafBundles.Top

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt

theorem charpoly_radius_change : AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.radiusChangeSameOperator :=
  AbsoluteGrothendieck.LeafBundles.RadiusChange.charpoly_radius_change_of_first_variable AbsoluteGrothendieck.LeafBundles.RadiusChange.exists_intermediate_polyradius_data AbsoluteGrothendieck.LeafBundles.RadiusChange.radiusChangeFirstVariable_thm

theorem charPolyBoundTheorem_holds : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split.charPolyBoundTheorem :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.CharacteristicPolynomial.charPolyBoundTheorem_of_intermediatePolyradiusData AbsoluteGrothendieck.LeafBundles.RadiusChange.exists_intermediate_polyradius_data charpoly_radius_change

theorem top_Split : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split.classSplittingTheorem :=
  splitting_of_first_variable_radius_change AbsoluteGrothendieck.LeafBundles.RadiusChange.radiusChangeFirstVariable_thm

theorem top_Decomp {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp] {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}
    (N : leafBundle S L Y) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S) :
    AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.exponentDecompositionExists N :=
  AbsoluteGrothendieck.LeafBundles.ClassDecomposition.decomposition_of_splitting_invariance N top_Split invariance_theorem hW hT hTT

theorem leafDecompositionInjectivePart_holds : AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.leafDecompositionInjectivePart :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ hN _ hT _ _ hTT N =>
    ⟨AbsoluteGrothendieck.LeafBundles.ClassDecomposition.TwoInj_thm N, top_Decomp N hN hT hTT⟩

theorem top_L : leafBundleSplittingTheorem :=
  leafBundleSplittingTheorem_of_classSplittingTheorem top_Split

theorem top_L' : leafBundleSplittingTheorem :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem.leaf_decomposition_of_injective_part leafDecompositionInjectivePart_holds

end AbsoluteGrothendieck.LeafBundles.Top
