import Gln.ArtinConjecture.GaloisFields.Statements.LevelComparison.FinitenessAndHeckeHomomorphism
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.FiniteIndexDescent
import Gln.ArtinConjecture.GaloisFields.Families.CohomologyFiniteness.TorsionFreeSubgroup
import Gln.ArtinConjecture.GaloisFields.Families.HeckeOperators.OpenIdeals
import Gln.ArtinConjecture.GaloisFields.Families.CoefficientLattice.FinitelyGenerated
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
set_option autoImplicit false
open CategoryTheory ArtinGalois.Fam
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.CohomologyFiniteIndex

theorem finite_coefficientQuotientRing {B : Base} (D : Datum B) (c : Coef B) (n : ℕ) (𝔞 : Ideal (LevelWeightDiamondAlgebra D c 0))
    (hp : (B.p : LevelWeightDiamondAlgebra D c 0) ^ n ∈ 𝔞) (hr : ∃ k, (RingHom.ker (levelAlgebraAugmentation D c 0)) ^ k ≤ 𝔞) : Finite (Rb D c n 𝔞) := by
  have := (ArtinGalois.Fam.openFin_holds B D c 0 𝔞 ⟨⟨n, hp⟩, hr⟩).2
  exact Finite.of_injective _ (RingHom.kerLift_injective (toLevelZeroQuotient n 𝔞))

theorem finite_level (hops : OpsIn2) {B : Base} (D : Datum B) (n cc : ℕ) (hcc : 1 ≤ cc) {R : Type} [CommRing R]
    (i : ℕ) (M : Type) [AddCommGroup M] [Module R M] [Finite M] (ρ : Representation R (LevelSubgroup D n cc) M) :
    Finite (groupCohomology (Rep.of (EquivariantFunctionsRep D (LevelSubgroup D n cc) ρ)) i) := by
  obtain ⟨V, hV, hTF, hO, hC⟩ := exists_sub D n cc hcc
  refine finite_up (LevelSubgroup D n cc) V (fun M _ _ _ σ i => ?_) i M ρ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hL⟩ := hops
  obtain ⟨Y, top, -, hY, ⟨e⟩⟩ := hL B D (lvl (LevelSubgroup D n cc) V) σ hTF hO hC
  refine ArtinGaloisProofs.CochainHomotopyLifting.finite_homology (fun j => ?_) e i
  obtain ⟨r, s, t, hts⟩ := hY j
  exact Finite.of_injective s (Function.LeftInverse.injective (g := t) fun x => LinearMap.congr_fun hts x)

end ArtinGaloisProofs.CohomologyFiniteIndex

theorem ArtinGalois.Fam.finHN_holds : ArtinGalois.Fam.CohomologyFiniteLengthOfOperators := by
  unfold ArtinGalois.Fam.CohomologyFiniteLengthOfOperators
  intro hops
  unfold ArtinGalois.Fam.LevelCohomologyFiniteLength ForAllLevelComparisonData
  intro B D c W0 n 𝔞 hp hr
  refine ⟨1, fun cc hcc πU hπ ψU ψP ψM ψΥ h1 h2 h3 h4 i => ?_⟩
  have hR : Finite (Rb D c n 𝔞) := ArtinGaloisProofs.CohomologyFiniteIndex.finite_coefficientQuotientRing D c n 𝔞 hp hr
  have := (ArtinGalois.Fam.descendedLatticeFreeSpanning_holds D c W0).2.1
  have : Finite (LatticeCoefficientModule D c W0 n (bI D c n 𝔞)) := Module.finite_of_finite (LevelWeightDiamondAlgebra D c n ⧸ bI D c n 𝔞)
  have : Finite ((LevelQuotientCochains D c W0 n 𝔞 cc).homology i) :=
    ArtinGaloisProofs.CohomologyFiniteIndex.finite_level hops D n cc hcc i _ (coefficientModuleRep D c W0 n (bI D c n 𝔞) cc)
  exact ⟨inferInstance, inferInstance⟩
