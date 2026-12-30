import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Multivectors.Germ.FamilyStatements
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Limits
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Patching
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.SphericalEigenvalues.Spherical.EulerPolynomial
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Multivectors.Germ.Partner
open ArtinGalois.Fam (Datum Loci FamilyThroughAnchor UnrAt SatAt PolynomialTendsto)
variable {J : ArtinGalois.Fam.Base} {D : Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : Loci D c} {φ0 : RamanujanSelberg.G D.K D.N → ℂ} (𝓕 : FamilyThroughAnchor 𝔊 φ0)

theorem eulerP (hF : Main.FamilyTheorems) (max : IsMax D) {w : RamanujanSelberg.Pl D.K} (hw : ↑J.p ∈ w.asIdeal) : ∃ (k : ℕ) (P : Polynomial 𝓕.TT),
    ∀ χ x Fs, 𝓕.Appr χ x Fs → (∀ᶠ n in NatHyperfilter, ArtinGalois.Aut.Sph (Fs n)) → ∃ a : ℕ → Multiset ℂ, (∀ᶠ n in NatHyperfilter, SatAt w (Fs n) (a n)) ∧
      PolynomialTendsto (fun n => ArtinGalois.Fam.hp J (a n)) (((J.p : PadicAlgCl J.p) ^ k)⁻¹ • P.map x) := SphericalTraceIntegrality.eulerP 𝓕 hF max.1 max.2 hw

variable [IsLocalRing 𝓕.HeckeRingScalarExtension] {B : Base J.p} {L : LimitField J.p} [B.Over L.toSubgroup] {X : Z.Family B.toZ L 𝓕.HeckeRingScalarExtension} (hF : Main.FamilyTheorems)
  (fits : B.toZ.Fits) (hL : ∀ g, g ∈ L ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) (hX : X.IsClassicalPointFamily 𝓕)
include hF fits hL hX

theorem lims (unr : ∀ w, UnrAt w φ0) : ∀ x ∈ X.pts, ∃ y : Fam.Pt J.p 𝓕.HeckeRingScalarExtension, y.x = x ∧ Fam.IsLim B ⟨J.b, J.κ⟩ L (X.π x) X.S₀ y.C :=
  PatchedFamilies.lims_unr hF fits hL hX unr

theorem patched (max : IsMax D) {W} (Y : Fam.Forms B W L 𝓕.HeckeRingScalarExtension) (sub : Y.pts ⊆ X.pts) (e : Y.π = X.π) : Y.Patched X.S₀ :=
  PatchedFamilies.patched hF fits hX max Y sub e

end ArtinSoluble.L.Multivectors.Germ.Partner
