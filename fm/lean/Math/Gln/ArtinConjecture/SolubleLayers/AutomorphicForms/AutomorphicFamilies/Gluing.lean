import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.RationalRankOne
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.IndependentPair
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.FamilyCharacters
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.Anticyclotomic.ConjugateDifference
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.QuadraticRankTwo.Main
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.InvariantHomomorphism
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.Anticyclotomic.RankOne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.InertiaImage
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphisms.IndexTwoExtension
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.DistinctConjugates.BasePointCharacters
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.InducedRepresentation.Main02
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.EigenvalueOne
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Reflections.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.Preliminaries.InvariantHomomorphism
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.RestrictionSurjective
import Gln.ArtinConjecture.GaloisFields.NumberFields.LargeField.EvenAndMonotone
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.BaseFieldProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.QuadraticFieldsProperties
import Gln.ArtinConjecture.GaloisFields.NumberFields.DihedralField.Properties
import Gln.ArtinConjecture.GaloisFields.NumberFields.AuxiliaryData.ResidueExtensionProperties
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.BasePoint.Main
import Gln.ArtinConjecture.GaloisFields.PadicHodgeTheory.Breaks.CharacterSum
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.UnitRank
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.Existence
import Gln.ArtinConjecture.GaloisFields.ClassFieldTheory.PadicHomomorphism.Main
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.AuxiliaryPrimes.Main
import Gln.ArtinConjecture.GaloisFields.Statements.GlobalData.AxisData
namespace ArtinSoluble.X.Fr
open ArtinGalois.BNodes21 ArtinGalois.BNodes23 ArtinGalois.BNodes28

theorem family_gluing : ArtinGalois.BNodes2.GlobalDataPropertyOfFirstStep := fun lam b23 =>
  have r := ArtinGalois.BNodes18.conjDistinctR0_holds
  have w := conjugatesDistinctOfInertia_holds inertiaG_holds
  largeImageOddComplexConjugation_holds lam (ArtinGalois.BNodes19.irreducibleOfConjugatesDistinct_holds r w) (oddComplexConjEigenvalueOfDistinct_holds r w b23 ArtinGalois.BNodes6.i9Onto_holds) b23
    (anticyclotomicOfNonInvariant_holds (nonInvariantOfIndependent_holds cycOne_holds indep2_holds)) (anticyclotomicRankOneOfRankTwo_holds quadraticRankTwo_holds cycPlus_holds) ArtinGalois.BNodes6.i9Onto_holds

theorem PropB2_4_holds : ArtinGalois.BNodes.ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ d9 d10 => ArtinGalois.Data.PropB2_4 d9 d10 :=
  family_gluing (ArtinGalois.AutomorphyLiftingGlobalData.l_lam_holds (ArtinGalois.AutomorphyLiftingGlobalData.l_abs_holds ArtinGalois.AutomorphyLiftingGlobalData.lamUnit_holds)) ArtinGalois.BNodes2.globalDataAuxiliaryProperty_holds

theorem PropB2_4ab_holds : ArtinGalois.BNodes.ForAllGlobalDataTen fun _ _ _ _ _ _ _ _ _ _ d9 d10 => ArtinGalois.AutomorphyLiftingGlobalData.PropB2_4ab d9 d10 := by
  intro p _ d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc P hP n a ha t ht
  have h := PropB2_4_holds p d1 d2 d3 d4 d5 d6 d7 d8 d9 d10 c hc P hP n a ha t ht
  exact ⟨h.1, h.2.1, trivial⟩

end ArtinSoluble.X.Fr
