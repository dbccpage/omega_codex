import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.OperatorExistence.ConvolutionOperator
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Classical
noncomputable section
namespace ArtinGalois.Fam

theorem heckeAlgebraOperatorsExist_holds {B : Base} : HeckeAlgebraOperatorsExist (B := B) := by
  intro D c W0 n 𝔞 cc hop hh
  by_cases hex : ∃ Rs, ArtinGaloisProofs.LocalLevelHeckeOperator.Valid D hh Rs
  · obtain ⟨Rs0, hR⟩ := hex
    exact ⟨ArtinGaloisProofs.LocalLevelHeckeOperator.convolutionOperatorRepHom D c W0 n 𝔞 cc hop.2.2 hh Rs0 hR, ArtinGaloisProofs.LocalLevelHeckeOperator.convolutionOperatorRepHom_isHeckeAlgebraOperator D c W0 n 𝔞 cc hop.2.2 hh Rs0 hR⟩
  · exact ⟨0, fun Rs h1 h2 => absurd ⟨Rs, h1, h2⟩ hex⟩

theorem heckeAlgebraOperatorsExistAllBases_holds : HeckeAlgebraOperatorsExistAllBases := fun _ => heckeAlgebraOperatorsExist_holds

end ArtinGalois.Fam
