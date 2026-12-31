import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.LocalComponent
import Gln.ArtinConjecture.GaloisFields.HeckeAlgebras.UnitaryGroup.InverseEigenvalues
set_option autoImplicit false
set_option linter.unusedVariables false
open scoped Matrix Classical DefiniteUnitaryGroup UnitaryBaseChange
open NumberField

theorem ArtinGalois.DC.heckeP_holds : ArtinGalois.DC.HeckeP := by
  unfold ArtinGalois.DC.HeckeP
  intro k _ _ B _ _ _ _ _ N C S A F l hU hO hN hD hH π hπ w hw hc
  have hirr : DefiniteUnitaryGroup.Irr (DefiniteUnitaryGroup.act UnitaryBaseChange.t1) π := hπ.2
  refine ⟨ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.comp_ex hD hN F l hπ hw hc, fun σ hσ ⟨F₀, hF₀, h0, hK₀⟩ => ?_⟩
  have FF := DefiniteUnitaryGroup.tFacts N k B C S F
  have hsph : σ.Sph := UnitarySimilitudeShimura.HeckePolynomialTransfer.sph_of_fix FF hirr hc (F.ψ w hw) hσ hF₀ h0
    (fun u hu => hK₀ u ((UnitarySimilitudeShimura.Cl.mem_Kw_iff₂ F hw hc u).1 hu))
  obtain ⟨α, hα, hsat⟩ := TameTaylorWilesSystems.sat_spec hσ.1 hsph
  refine ⟨hsph, by rw [hsat]; simp [AutomorphicRepresentationsGL.ms], fun f hf hK i hi J => ⟨fun hJ => ?_, fun hJ => ?_⟩⟩
  · rw [hsat]
    exact ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.eig_fwd F hirr hw hc hσ hα hf hK hi hJ
  · rw [hsat]
    exact ArtinGaloisProofs.SplitPlaceHeckeEigenvalues.eig_inv F hirr hw hc hσ hα hf hK hi hJ
