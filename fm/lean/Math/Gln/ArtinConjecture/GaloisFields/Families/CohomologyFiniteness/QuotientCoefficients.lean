import Gln.ArtinConjecture.GaloisFields.Statements.FiniteModel.LevelInclusion
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.FiniteIndexDescent
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.TorsionFreeSubgroup
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.OpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyComparison.Part02
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LevelCohomologyFinite

theorem finite_level {B : Base} (D : Datum B) (n cc : ℕ) (hcc : 1 ≤ cc) {R : Type} [CommRing R]
    (i : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Finite M] (ρ : Representation R (LevelSubgroup D n cc) M) :
    Finite (groupCohomology (Rep.of (EquivariantFunctionsRep D (LevelSubgroup D n cc) ρ)) i) := by
  obtain ⟨V, hV, hTF, hO, hC⟩ := ArtinGaloisProofs.CohomologyFiniteIndex.exists_sub D n cc hcc
  refine ArtinGaloisProofs.CohomologyFiniteIndex.finite_up (LevelSubgroup D n cc) V (fun M _ _ _ σ i => ?_) i M ρ
  obtain ⟨Y, top, -, hY, ⟨e⟩⟩ := ArtinGalois.Fam.lem5A_holds B D (ArtinGaloisProofs.CohomologyFiniteIndex.lvl (LevelSubgroup D n cc) V) σ hTF hO hC
  refine ArtinGaloisProofs.CochainHomotopyLifting.finite_homology (fun j => ?_) e i
  obtain ⟨r, s, t, hts⟩ := hY j
  exact Finite.of_injective s (Function.LeftInverse.injective (g := t) fun x => LinearMap.congr_fun hts x)

end ArtinGaloisProofs.LevelCohomologyFinite

theorem ArtinGalois.Fam.finCc_holds : ArtinGalois.Fam.FinCc := by
  unfold ArtinGalois.Fam.FinCc
  intro B D c W0 _ _ n 𝔞 hopen cc hop i
  have : Finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞) := (ArtinGalois.Fam.openFin_holds B D c n 𝔞 hopen).2
  have := (ArtinGalois.Fam.descendedLatticeFreeSpanning_holds D c W0).2.1
  have : Finite (LatticeCoefficientModule D c W0 n 𝔞) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ 𝔞)
  exact ArtinGaloisProofs.LevelCohomologyFinite.finite_level D n cc hop.2.1 i _ (coefficientModuleRep D c W0 n 𝔞 cc)
