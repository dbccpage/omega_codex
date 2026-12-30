import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PatchedFamilies.AuxiliaryFamily
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.AuxiliaryFamily
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Limits
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.PatchedFamilies
variable {J : ArtinGalois.Fam.Base} {D : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {φ : RamanujanSelberg.G D.K D.N → ℂ} {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ}

theorem Lims.wt {B : Z.Base J.p} {L} {X : Z.Family B L 𝓕.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily 𝓕) (x) (hx : x ∈ X.pts) :
    ∀ᶠ m in NatHyperfilter, ∀ g, (X.π x m).wt g = Basic.weights ⟨J.b, J.κ⟩ := by
  obtain ⟨χ, _, _, -, ⟨cl, ⟨_, hf, -⟩, -⟩, is⟩ := hX.forms x hx
  obtain ⟨-, -, -, ex, uq, -⟩ := Fam.Partner.moreF.weights J D c
  obtain ⟨χ', a, b, m, -⟩ := ex χ.μ χ.δ cl.2.1 χ.fδ
  rw [uq _ _ a b] at m
  filter_upwards [is, hf] with n is hf g
  rw [Main.LayerFamilies.wt_eq Fam.Partner.arch m hf.1.2.2.1 is, Fam.Tr.weights_eq]

theorem Lims.spectralFunctionsAnalytic_base_of_familyTheorems (B : Base J.p) (hF : Main.FamilyTheorems) : Fam.SpectralFunctionsAnalytic B := fun fits _ _ _ _ 𝓕 _ hL _ =>
  ⟨FamilyThroughAnchor.exists_family 𝓕 fits hL, fun _ hX => ⟨FamilyThroughAnchor.interpolates 𝓕 fits hL hX (Lims.wt hX), lims hF fits hL hX⟩⟩
end ArtinSoluble.L.PatchedFamilies
