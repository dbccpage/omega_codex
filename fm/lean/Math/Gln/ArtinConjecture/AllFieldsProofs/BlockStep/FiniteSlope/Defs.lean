import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.CoefficientDefs
import Gln.ArtinConjecture.AllFields.EveryField.BlockStep.LawsDefs
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.Patching
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.FiniteSlopeHomology
open CategoryTheory ArtinAllFields.CyclicPatchedModules ArtinAllFields.EF.Sh ArtinAllFields.EF.BlockStep₂ IsLocalRing HomologicalComplex


def J {𝔒 : Type} [CommRing 𝔒] (ϖ : 𝔒) (j : ℕ) : Ideal (DiscRing₂ 𝔒) :=
  DiscRing₂.I 𝔒 ⊔ Ideal.span {(MvPowerSeries.C ϖ : DiscRing₂ 𝔒)} ^ j

theorem I_le_J {𝔒 : Type} [CommRing 𝔒] (ϖ : 𝔒) (j : ℕ) : DiscRing₂.I 𝔒 ≤ J ϖ j := le_sup_left

abbrev pt {𝔒 : Type} [CommRing 𝔒] (L : Type) [Field L] [Algebra 𝔒 L] : DiscRing₂ 𝔒 →+* L :=
  (algebraMap 𝔒 L).comp MvPowerSeries.constantCoeff


end ArtinAllFieldsProofs.FiniteSlopeHomology
