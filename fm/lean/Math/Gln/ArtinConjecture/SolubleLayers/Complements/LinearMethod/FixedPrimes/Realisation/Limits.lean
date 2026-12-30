import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.LimitForms.Hypotheses
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.Archimedean
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FamilyProperties
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Fam
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} {K : LimitField J.p} {D D' : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}

theorem lim_all (hF : Main.FamilyTheorems) (fin : ArtinGalois.ReciprocityTheoremAssembly.FIn) (hB : B.toZ.Fits) (hK : ∀ g, g ∈ K ↔ toAbsoluteGalois J.p g ∈ D.K.fixingSubgroup) [B.Over K.toSubgroup] {𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ}
    {X : Z.Family B.toZ K 𝓕.HeckeRingScalarExtension} (hX : X.IsClassicalPointFamily 𝓕) (unr : ∀ w : RamanujanSelberg.Pl D.K, ↑J.p ∈ w.asIdeal → ¬ D.LiesAbovePlaceSet₂ D.P w → ArtinGalois.Fam.UnrAt w φ) {x} (hx : x ∈ X.pts) (e : ℕ)
    (h : ∀ v : QPlace, v.char ≠ J.p → Place.ofQ J.p v ∈ X.S₀ → ∀ᶠ m in NatHyperfilter, ToralAt (X.π x m) v (J.p ^ e)) : Lim X x := 
  Tr.classicalPoint_limitForm hF Fam.Partner.moreF Fam.Partner.arch hB hK hX unr hx e h

end ArtinSoluble.L.Fix.LimitFormRealisation
