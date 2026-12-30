import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.LimitClasses.LimitClassProperties
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.LeafBundles.ClassDecomposition.ClassProjectors.LatticeSubgroup

namespace AbsoluteGrothendieck.LeafBundles.ClassDecomposition

open AbsoluteGrothendieck.PadicPeriodAnalysis.Defs AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt AbsoluteGrothendieck.PadicPeriodAnalysis.LeafBundleTheorem MvPowerSeries

open scoped Classical

noncomputable section

variable {p : ℕ} [Fact p.Prime] {Cp : Type} [NontriviallyNormedField Cp]
    [IsUltrametricDist Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [CharZero Cp]
    {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MulSemiringAction G Cp]

variable {S : W4Base p Cp G} {L : LeafData S} {Y : leafFunctionData S L}

theorem exponentDecompositionExists_of_tower_of_horizontal (N : leafBundle S L Y) (hLa : imageClosedAddSubgroup) (hW : W4Norm S)
    (hTow : hasLevelTower N) (hH : horizontalGeneration N) : exponentDecompositionExists N := by
  obtain ⟨h0, hsub, hdot, hclosed⟩ := hLa p Cp G S hW
  obtain ⟨μ, X, F, hpos, hanti, hlim, hLvl, hRef⟩ := hTow
  obtain ⟨j0, hstab⟩ := exists_card_classes_eventually_const h0 hsub hLvl hRef
  exact ⟨limitClasses S μ X j0, limitClassIdempotent N μ X F j0, limitClassRank N μ X F j0,
    isExponentDecomposition_limitClasses h0 hLvl hRef hpos hanti hlim,
    limitClasses_triangularization_of_horizontalGeneration h0 hsub hLvl hRef hstab hpos hanti hlim hH,
    limitClasses_equivariance h0 hsub hLvl hRef hstab hpos hanti hlim hdot hclosed⟩

theorem exponentDecompositionExists_of_tower (N : leafBundle S L Y) (hW : W4Norm S)
    (hTow : hasLevelTower N) (hH : horizontalGeneration N) : exponentDecompositionExists N :=
  exponentDecompositionExists_of_tower_of_horizontal N imageClosedAddSubgroup_holds hW hTow hH

def towerOfSplitting (N : leafBundle S L Y) : Prop :=
  AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split.classSplittingTheorem → almostInvariantTheoremMonomial → directImagesExist N → W4Norm S → S.taAreMonomialVariables → openSubgroupLatticeActionStatement S → hasLevelTower N

theorem decomposition_of_directImages_tower (N : leafBundle S L Y) (hS : AbsoluteGrothendieck.PadicPeriodAnalysis.Stmt.Split.classSplittingTheorem) (hI : almostInvariantTheoremMonomial)
    (hP : directImagesExist N) (hW : W4Norm S) (hT : S.taAreMonomialVariables) (hTT : openSubgroupLatticeActionStatement S)
    (hTow : towerOfSplitting N) (hH : horizontalGeneration N) : exponentDecompositionExists N :=
  exponentDecompositionExists_of_tower N hW (hTow hS hI hP hW hT hTT) hH

end

end AbsoluteGrothendieck.LeafBundles.ClassDecomposition
