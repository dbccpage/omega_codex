import Gln.ArtinConjecture.GaloisFields.Statements.Periods.LocalInvarianceHypotheses
import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.LocalComponents.Isomorphism
import Gln.ArtinConjecture.GaloisFields.LFunctions.LocalFactors.GammaIsomorphismInvariance
set_option autoImplicit false
noncomputable section
open NumberField

theorem ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.inertWhittakerModelsAgree_holds : ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.InertWhittakerModelsAgree := by
  unfold ArtinGalois.AutomorphicHeckeAnalysis.PeriodInvariancePremises.InertWhittakerModelsAgree
  intro k _ _ g n Tw i τ v h φ φ' σ σ' hm hl hm' hl'
  exact ArtinGaloisProofs.GammaFactorOfParameter.whittakerModel_eq_of_iso₄ (ArtinGaloisProofs.WhittakerKirillovProducts.loc_same (Nat.succ_pos _) (ArtinGaloisProofs.WhittakerKirillovProducts.mem_sat hm' hm) hl' hl) _
