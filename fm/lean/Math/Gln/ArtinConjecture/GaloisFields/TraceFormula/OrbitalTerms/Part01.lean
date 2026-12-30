import Gln.ArtinConjecture.GaloisFields.Statements.ConditionalForms.Part30
import Gln.ArtinConjecture.GaloisFields.TraceFormula.OrbitConvergence.Main
set_option autoImplicit false

theorem ArtinGalois.AutomorphicHeckeAnalysis.Or.xThC_holds : ArtinGalois.AutomorphicHeckeAnalysis.Or.XThC := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.Or.XThC
  intro hsc hcs _hun hthu hin htr hsat hfc
  exact ((ArtinGalois.AutomorphicHeckeAnalysis.Sq.xConv_holds hsc hcs hin htr hsat hfc hthu).1 : ArtinGalois.AutomorphicHeckeAnalysis.Sp.ThC) hin htr hsat hfc
