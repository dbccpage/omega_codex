import Gln.ArtinConjecture.GaloisFields.Statements.EpsilonFactors.Unramified
import Gln.ArtinConjecture.GaloisFields.GaloisRepresentations.WeilDeligneRegularity.Main
import Gln.ArtinConjecture.SolubleLayers.AutomorphicForms.Chebotarev.ClassicalStatements
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.temperedIsGeneric_holds : ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.UnramifiedEpsilonTempered.TemperedIsGeneric
  intro a ε rr hL x N τ _ hT
  obtain ⟨k, d, V, hE, hS⟩ := hT
  have hSm : ArtinGalois.Par.SmallF (rr x N τ) := by
    refine ⟨k, d, V, fun _ => 0, fun i => ⟨hE i, by norm_num⟩, ?_, ?_⟩
    · convert hS using 2 <;> simp
    · convert hS using 2 <;> simp
  exact ((ArtinSoluble.X.d8.Checks_holds a ε rr hL).2 x N τ).2 (ArtinGalois.AutomorphicHeckeAnalysis.SmallParameterRegular.regSmall_holds x N _ hSm)
