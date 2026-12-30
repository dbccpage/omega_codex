import Gln.ArtinConjecture.GaloisFields.Families.AuxiliaryPlaces.BlockCondition
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.HarishChandraDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TransposeInverse.GenericTwist
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.TwistLocal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.Main
import Gln.ArtinConjecture.GaloisFields.Adeles.StandardCharacter.TateCharacter
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Duality.SelfDual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Genericity.GlobalWhittakerFunctional
import Gln.ArtinConjecture.GaloisFields.Adeles.AdditiveCharacter.Nondegenerate
import Gln.ArtinConjecture.GaloisFields.Adeles.FourierUniqueness.Main
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.ColumnIntegrals.Induction
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WhittakerNonvanishing.Main
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.ProductMeasures.ShearInvariance
import Gln.ArtinConjecture.GaloisFields.LinearAlgebra.Minors.MatrixMultiplicationMap
import Gln.ArtinConjecture.GaloisFields.MeasureTheory.ProductMeasures.SumIndexEquivalence
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.Cuspidality.ProductBoxCondition
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.LocalFrobeniusRoots
open LocalCorrespondence (WD)
open ArtinGaloisProofs.F8_blocks (weilCharacterValue)

theorem genIn : ArtinGalois.CuspidalCohomologyInputs.GenIn :=
  ArtinGalois.F3G.genOf_holds
    (ArtinGalois.GlobalWhittakerIntegral.globalWhittakerOfFourier_holds ArtinGalois.GlobalWhittakerIntegral.nonDeg_holds ArtinGalois.GlobalWhittakerIntegral.fourier_uniqueness_holds
      ⟨ArtinGalois.GlobalWhittakerIntegral.shearI_holds, ArtinGalois.GlobalWhittakerIntegral.linI_holds, ArtinGalois.GlobalWhittakerIntegral.adelicQuotientIntegralBasics_holds, ArtinGalois.GlobalWhittakerIntegral.cuspI_holds⟩
      ArtinGalois.GlobalWhittakerIntegral.eqOf_holds ArtinGalois.GlobalWhittakerIntegral.whittakerNeZeroOfFourierUniqueness_holds)
    ArtinGalois.F3G.psiW_holds ArtinGalois.F3G.selfDual_holds ArtinGalois.F3G.genTwist_holds ArtinGalois.F3G.genLoc_holds

variable {x : LocalCorrespondence.LF} {n : ℕ}

theorem roots_charpoly_of_isSum {U : Fin n → WD x 1} {V : WD x n} (h : WD.IsSum U 0 V) (g : x.W) :
    (V.ρ g).charpoly.roots = (Finset.univ : Finset (Fin n)).val.map (fun k => weilCharacterValue (U k) g) := by
  obtain ⟨J, hJ, h1, -⟩ := ArtinGaloisProofs.f42.sum_mat h
  obtain ⟨u, rfl⟩ := hJ
  have e : V.ρ g = u.val * Matrix.diagonal (fun k => weilCharacterValue (U k) g) * u⁻¹.val := by
    show _ = _ * Matrix.diagonal (fun k => (U k).ρ g 0 0) * _
    rw [← h1 g, mul_assoc, Units.mul_inv, mul_one]
  rw [e, Matrix.coe_units_inv, Matrix.charpoly_units_conj, Matrix.charpoly_diagonal, Finset.prod_eq_multiset_prod]
  rw [← Polynomial.roots_multiset_prod_X_sub_C
    ((Finset.univ : Finset (Fin n)).val.map (fun k => weilCharacterValue (U k) g)), Multiset.map_map]
  rfl

end ArtinGaloisProofs.LocalFrobeniusRoots
