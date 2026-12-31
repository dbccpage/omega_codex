import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.Statements
import Gln.ArtinConjecture.GaloisFields.Families.HidaVanishing.RootCriterion
import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Basic
set_option autoImplicit false
open Filter
noncomputable section
namespace ArtinGaloisProofs.HidaVanishing
open ArtinGalois.Fam ArtinGalois.Fam.HidaVanishing ArtinSoluble
open DworkFamily.St (Ql)

theorem pDn : ArtinGalois.Fam.HidaVanishing.PDn := by
  intro hS hD B D c' g hg
  obtain ⟨m, ⟨eW⟩⟩ := (hS B D c').1
  let P := Iwasawa.pushEquiv (A := c'.O) eW
  obtain ⟨ev, hevA, hevG, hevk⟩ := (hD B c' m).1 (P g) ((map_ne_zero_iff _ P.injective).2 hg)
  refine ⟨ev.comp P.toRingEquiv.toRingHom, ⟨fun o => (congrArg ev (P.commutes o)).trans (hevA o), fun w => ?_⟩, hevk⟩
  have : P (Iwasawa.of c'.O w) = Iwasawa.of c'.O (eW w) := Iwasawa.push_of _ w
  show IsOfFinOrder (ev (P _))
  rw [this]
  exact hevG _

end ArtinGaloisProofs.HidaVanishing
