import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.AutomorphicFamilies.InertTestFunctions.GammaMeasurable
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.SphericalVector
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.Irreducible
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.QuotientParameter
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.Generic
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedRepresentations.CharacterExistence
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedInduction.Assembly
import Gln.ArtinConjecture.GaloisFields.PadicGroups.ShintaniFormula.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.WhittakerGauge.Main
import Gln.ArtinConjecture.GaloisFields.PadicGroups.UnramifiedWhittaker.ConjugateParameters
namespace ArtinSoluble.X.OutI
open ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedFamilySplitPlace ArtinGalois.AutomorphicHeckeAnalysis.URep2

theorem families : Families := by
  intro k _ _ w D N hN t ht Ω _ e hs he
  have hU : URepSt := uRepOf_holds unramifiedCharactersExist_holds uParQ_holds uGen_holds unitary_unramified_induction_irreducible uSphI_holds llc
  choose τ v W h1 h2 _ h4 h5 h6 h7 using fun o =>
    ArtinGaloisProofs.UnramifiedFamily.pt hU shintaniCasselmanShalikaFormula_holds w D hN D.ψ D.cont D.ne t ht (e o) (he o)
  have hg : ∀ o, (τ o).Generic := fun o => (LocalCorrespondence.LocalGenericityComparison.gen (τ o) D.ψ D.cont D.ne).2
    ⟨W o, LocalCorrespondence.GenericIrreducibleCharacters.wh (τ o) D.ψ ▸ h6 o, fun h => by simpa [h] using h5 o⟩
  exact ⟨τ, W, fun o => ⟨h4 o, h7 o⟩, h5, fun a ε r h o => h2 o a ε r h, h6, h1,
    measurable_gam hs (fun o i h => by simpa [h] using he o i) hg h1 h2 D,
    uGaugeSt_holds k w D N hN D.ψ t ht Ω e he W fun o => ⟨h4 o, h7 o⟩⟩

theorem inert_testFunctions_holds : ArtinGalois.AutomorphicHeckeAnalysis.Sx.LocalOutsideInertNormalisedClaim := inert_testFunctions_of_families families

end ArtinSoluble.X.OutI
