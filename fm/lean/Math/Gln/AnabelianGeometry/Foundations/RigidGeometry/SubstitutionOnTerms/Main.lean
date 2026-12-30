import Mathlib
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnTerms.RootOnDisc
import Gln.AnabelianGeometry.Foundations.PadicHodgeTheory.CoverConstruction.GaloisAction
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.Linearity
import Gln.AnabelianGeometry.Foundations.RigidGeometry.OneUnitClasses.CompatibleSystemsLimit
import Gln.AnabelianGeometry.Foundations.RigidGeometry.SubstitutionOnClasses.Main
noncomputable section
open Classical Filter Topology
set_option linter.unusedSectionVars false
namespace PadicSections.G.LocalCurveModels
open PadicSections.B PadicSections.G.SectionDatumSenTheory

theorem substitution_on_terms_of (hN4 : N4) : O6f := by
  intro l f r r' _ k ρ R Ω κ _ _ _ P b a ε E S S' F _ _ M τ X s ζ s' hs ht hτ hzh hmo hmo' hrk hs1 hs2 T W α w J J'
    hAl hIs
  have h : ∀ t, ‖ζ t‖ ≤ ‖t‖ := fun t => (hzh.2.1 t).1
  have h' : ∀ t, ‖ζ.symm t‖ ≤ ‖t‖ := fun t => (hzh.2.1 t).2
  have hc : ∀ c, ζ (S.C.c c) = S.C.c c := hzh.2.2.1
  have hA : ∀ x ∈ S.C.A, ζ.symm x ∈ S.C.A := fun x hx => (hmo' x).2.1 hx
  have hB : ∀ x ∈ S.C.B, ζ.symm x ∈ S.C.B := fun x hx => (hmo' x).2.2 hx
  have hRk : ∀ x, S.CoverSeriesCondition x → S.CoverSeriesCondition (ζ.symm x) := fun x hx => (hrk x hx).2
  obtain ⟨π, U, hU⟩ := hzh.2.2.2.2.2.1
  have hρ := heightTwoPeriodRing_norm_bounds P
  have hU1 : U1 w := lt_of_le_of_lt hAl.1 hρ.2.1
  exact ⟨TransportedTerm T ζ h' hc hA hB hRk, CoeffwiseEquivSymm W ζ h h' α, CoeffwiseEquivSymm W ζ h h' w, Al_transportedTerm T W ζ h h' hc hA hB hRk hAl,
    substitutionRoot_Is hN4 T ζ h h' hc hA hB hRk hmo π U hU s' hs1 J J' hIs, fun γ => la_coeffwiseEquivSymm W ζ h h' hc hU1 γ⟩

theorem substitution_on_terms : O6f := substitution_on_terms_of (compatibleSeqPadicLinearity_holds oneUnitNormalForm_holds compatibleSystemsLimit_holds)

theorem substitution_on_classes : O6e := substitution_on_classes_of (compatibleSeqPadicLinearity_holds oneUnitNormalForm_holds compatibleSystemsLimit_holds)

end PadicSections.G.LocalCurveModels
