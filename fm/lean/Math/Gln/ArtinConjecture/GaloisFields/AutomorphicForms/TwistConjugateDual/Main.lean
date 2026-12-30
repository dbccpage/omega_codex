import Gln.ArtinConjecture.GaloisFields.Statements.AutomorphicHypotheses.LocalLanglandsBridge
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.TwistLocal
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.Dual
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.TwistConjugateDual.ConjugateLocal

set_option autoImplicit false
noncomputable section
open scoped Classical

theorem ArtinGalois.Fam.n_InTw_holds : ArtinGalois.Fam.N_InTw := by
  intro hL _ K _ n φ h
  refine ⟨fun η hη => ArtinGaloisProofs.F8B_tw.tw_ex hη h, fun g hg => ArtinGaloisProofs.F8B_tw.exists_cuspidal_conjugate hg h, ArtinGaloisProofs.F8B_tw.exists_dual_cuspForm h,
    fun η φ' hη h' t => ⟨ArtinGaloisProofs.F8B_tw.tw_par hη h h' t, fun a ε r hr w V hV => ArtinGaloisProofs.F8B_tw.tw_loc hη h h' t hr w V hV⟩,
    fun φ' h' t => ⟨ArtinGaloisProofs.F8B_tw.parE_neg_of_dual h h' t, fun a ε r hr w V hV => ArtinGaloisProofs.F8B_tw.exists_finiteParameter_isDual h h' t hr w V hV⟩,
    fun g s φ' hs h' t => ⟨ArtinGaloisProofs.F8B_tw.embeddingParameter_of_conjugate hs h h' t,
      fun a ε r hr w w' P V hP hP' hV => ArtinGaloisProofs.F8B_tw.exists_localParameter_isRes_of_conjugate hL hs h h' t hr w w' P V hP hP' hV⟩⟩
