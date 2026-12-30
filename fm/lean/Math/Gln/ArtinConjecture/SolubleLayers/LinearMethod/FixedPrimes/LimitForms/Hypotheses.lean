import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.Hypotheses.Defs
import Gln.ArtinConjecture.SolubleLayers.Main.LayerFamilies.Defs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.ClassicalPointLimitForms
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Families.InducedAxis.FamilyStatements
import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.FamilySystem
namespace ArtinSoluble.L.Fix.LimitFormRealisation
open Fam
variable {J : ArtinGalois.Fam.Base} {B : Base J.p} {K : LimitField J.p} {D D' : ArtinGalois.Fam.Datum J} {c : ArtinGalois.Fam.Coef J} {𝔊 : ArtinGalois.Fam.Loci D c} {𝔊' : ArtinGalois.Fam.Loci D' c}
  {φ : RamanujanSelberg.G D.K D.N → ℂ} {φ' : RamanujanSelberg.G D'.K D'.N → ℂ}

def Lim {A : Type} [CommRing A] (X : Z.Family B.toZ K A) (x : A →+* Ultra ℂ_[J.p]) : Prop :=
  haveI := X.isLocalRing
  ∃ y : Fam.Pt J.p A, y.x = x ∧ IsLim B ⟨J.b, J.κ⟩ K (X.π x) X.S₀ y.C

def OnPts (𝓕' : ArtinGalois.Fam.FamilyThroughAnchor 𝔊' φ') (𝓕 : ArtinGalois.Fam.FamilyThroughAnchor 𝔊 φ) (f : 𝓕'.TT →+* 𝓕.TT) : Prop :=
  ∃ d ≠ 0, ∀ χ x Fs, 𝓕.Appr χ x Fs → x d ≠ 0 → ∃ χ' Fs', 𝓕'.Appr χ' (x.comp f) Fs' ∧ ∀ᶠ n in NatHyperfilter, ArtinGalois.Fam.IsCuspidalBaseChange₃ (Fs n) (Fs' n)

end ArtinSoluble.L.Fix.LimitFormRealisation
