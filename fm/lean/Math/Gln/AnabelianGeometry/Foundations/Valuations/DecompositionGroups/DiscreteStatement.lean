import Gln.AnabelianGeometry.Foundations.Valuations.DecompositionGroups.ResiduesConstant

noncomputable section

namespace PadicSections
namespace G
namespace AffineCurveCorrespondences

open B HR OrderBoundAtPoint RamifiedWittVectors FunctionFieldLFunctionRoots

def DiscreteAndConstantsUnramified : Prop := ForallGlobalFunctionField fun p _ _ _ K _ _ => ∀ w : ValuationSubring (HE.Cl K), w ≠ ⊤ →
  ∀ F : IntermediateField K (HE.Cl K), FiniteDimensional K F →
    (∃ u, IsUniformiserOfSubfield F.toSubfield w u) ∧ ∀ u, IsUniformiserOfSubfield F.toSubfield w u → IsUniformiserOfSubfield (Subfield.closure ((F : Set (HE.Cl K)) ∪ HE.kSet (K := K) p)) w u

theorem decompositionGroupBasics_of_discreteAndConstantsUnramified (hU : DiscreteAndConstantsUnramified) : DecompositionGroupBasics := by
  intro p l _ _ hpl ka K _ _ _ _ _ hK w hw
  have : CharP ka p := (algebraMap ka K).charP (algebraMap ka K).injective p
  have : CharP (HE.Cl K) p := charP_of_injective_algebraMap (algebraMap K (HE.Cl K)).injective p
  have : CompactSpace (HE.GK K) := absoluteGaloisCompact_holds K
  refine ⟨fun M w' hag => exists_conj_of_agree_on_intermediateField (placesOverPlaceConjugate_holds p l hpl ka K hK) M w w' hag,
    fun g => inertIffFixesPlaceAndConstants_holds p l hpl ka K hK g w hw, exists_constant_residue hK w hw, isClosed_setOf_act_eq w w,
    hU p l hpl ka K hK w hw⟩

end AffineCurveCorrespondences
end G
end PadicSections
