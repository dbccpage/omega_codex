import Gln.ArtinConjecture.GaloisFields.HomologicalAlgebra.RetractData.HomotopyTransport
import Gln.ArtinConjecture.GaloisFields.Families.ComplexIndependence.FiniteLevel
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.SphericalCommutativity.RightInvariance
import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory ArtinGalois.Fam NumberField IsDedekindDomain
open HomologicalComplex (homologyMap)
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.RetractFromCohomologyInjection
open ArtinGaloisProofs.CochainHomotopyLifting ArtinGaloisProofs.DoubleCosetLeftReps
variable {B : Base} {D : Datum B}

theorem top_eq {c : Coef B} {W0 : BasicWeightData D} {n cc : ℕ} {𝔞 : Ideal (LevelWeightDiamondAlgebra D c n)} {w : RamanujanSelberg.Pl D.K}
    (hw : ¬ D.LiesAbovePlaceSet₂ (↑D.S0 ∪ D.AuxiliaryPlaceSet₂ n) w) {i : ℕ}
    {ψ ψ' : FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc) ⟶ FuR D (LevelSubgroup D n cc) (coefficientModuleRep D c W0 n 𝔞 cc)}
    (h : IsTop D _ _ w i ψ) (h' : IsTop D _ _ w i ψ') : ψ = ψ' := by
  obtain ⟨π, hπ⟩ := exists_unif (D := D) w
  have hπ0 : π ≠ 0 := ArtinGaloisProofs.DoubleCosetSumOperator.unif_ne hπ
  have he : ∀ j : Fin D.N, (if j.val < i then π else 1) ≠ 0 := fun j => by
    split_ifs
    · exact hπ0
    · exact one_ne_zero
  obtain ⟨Rb, hR, hRt⟩ := exists_reps (dg _ he)
  apply hom_eq
  intro f g
  rw [op_eval hw c W0 𝔞 _ hR hRt (fun t ht => h π hπ t ht) f g,
    op_eval hw c W0 𝔞 _ hR hRt (fun t ht => h' π hπ t ht) f g]

end ArtinGaloisProofs.RetractFromCohomologyInjection
