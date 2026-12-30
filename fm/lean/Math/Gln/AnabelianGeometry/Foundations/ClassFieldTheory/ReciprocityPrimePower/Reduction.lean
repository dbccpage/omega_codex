import Mathlib
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityPrimePower.Telescoping
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Reduction
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Kummer
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.Units
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityLocal.Main
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityTame.StableRoot
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.Reciprocity.FinitePlacesAbove
import Gln.AnabelianGeometry.Foundations.ClassFieldTheory.ReciprocityGlobal.Main

noncomputable section

open scoped Classical

namespace PadicSections
namespace G
namespace FunctionFieldLFunctionRoots

open HE

theorem unramifiedCharPowerReciprocity_of (hRestrictionMapsStabilizers : UnramifiedCharacterTrivialOnStabilizer) (hB : IndexRatioProductOverDivisorOne) : UnramifiedCharPowerReciprocity := by
  intro l p _ hp hlp ka K _ _ _ _ _ hK M et hM hop hin hord a D ha hD _
  subst hM
  have hin' : ∀ w : ValuationSubring (Cl K), w ≠ ⊤ → ∀ i, InertAt i w → et i = 1 :=
    fun w hw i hi => hin w hw (by simp) i hi
  obtain ⟨ph, hph0⟩ := FrobeniusTowerRestriction.exists_frobenius_holds p ka K hp hK
  have hph : ∀ c ∈ kSet (K := K) p, ph c = c ^ Nat.card ka := fun c hc =>
    hph0 c (Subfield.subset_closure hc)
  refine reciprocity_frobenius_reduction hp hK et ph hph ha hD ?_
  intro g hg
  have hst := hRestrictionMapsStabilizers l p hp hlp ka K hK et hop hin'
  choose T hT using constantExtensionPlacesOverFinite_holds p hp ka K hK
  have hB' := hB l p hp hlp ka K hK et hop hin' hord ph hph a D ha hD T (fun x _ => hT x)
  have hA : ∀ x ∈ D.support, ∏ P ∈ T x, frobeniusIndexRatio p et ph P.1 = (et (g x))⁻¹ := fun x hx =>
    telescoping_of_trivial_on_stabilizers hp hK et hst ph hph x (g x) (mem_geometricGroupOfSubfield_of_fixes_constants (g x) (hg x hx).1) (hg x hx).2
      (T x) (hT x)
  rw [Finset.prod_congr rfl fun x hx => by rw [hA x hx]] at hB'
  simp only [inv_zpow', zpow_neg] at hB'
  rw [Finset.prod_inv_distrib, inv_eq_one] at hB'
  exact hB'

theorem reciprocity_of_indexRatioProductOverDivisorOne (hRestrictionMapsStabilizers : UnramifiedCharacterTrivialOnStabilizer) (hB : IndexRatioProductOverDivisorOne) : GaloisCharacterReciprocity :=
  reciprocity_of_weilReciprocity_of_unramified tameCharacterIsKummer_holds kummerRootUnitAfterScaling_holds frobeniusQuotientMemConstantExt_holds constantExtensionPlacesOverFinite_holds
    tameCharacterFrobeniusValue_holds frobeniusQuotientWeilReciprocity_holds (unramifiedCharPowerReciprocity_of hRestrictionMapsStabilizers hB)

end FunctionFieldLFunctionRoots
end G
end PadicSections
