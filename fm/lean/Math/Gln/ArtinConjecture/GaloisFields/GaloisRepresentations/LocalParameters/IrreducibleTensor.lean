import Gln.ArtinConjecture.GaloisFields.Statements.ThetaSystems.EllipticParameterShape
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.LocalParameters.TensorLFactorTrivial
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.EigensystemFiniteness.FixedVectors
set_option autoImplicit false

theorem ArtinGalois.BaseChangeLemmaOfInputs.irreducibleTensorLFactorClaim_holds : ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactorClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactorClaim ArtinGalois.BaseChangeLemmaOfInputs.IrreducibleTensorLFactor
  intro x n m V V' U hmn hV hT Φ s hΦ
  exact ArtinGaloisProofs.IrreducibleTensor.inv_lFactor_tensor_eq_one V V' U hmn hV hT Φ s hΦ

theorem ArtinGalois.BaseChangeLemmaOfInputs.sphericalCuspFormTranslateClaim_holds : ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslateClaim := by
  unfold ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslateClaim ArtinGalois.BaseChangeLemmaOfInputs.SphericalCuspFormTranslate
  intro F _ _ n φ h hS hC
  exact Submodule.subset_span ⟨hS, ArtinGaloisProofs.B3fin.cusp_right hC h, ArtinGaloisProofs.B3fin.sat_right h⟩
