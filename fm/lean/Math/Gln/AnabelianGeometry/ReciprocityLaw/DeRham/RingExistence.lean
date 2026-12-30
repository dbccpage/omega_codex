import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingFontaine
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingHypotheses
import Gln.AnabelianGeometry.ReciprocityLaw.DeRham.RingTransport

set_option autoImplicit false

namespace MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
open AbelianMotives.ClassicalResults₂

theorem exists_subfield (L : Type) [Field L] [NumberField L] :
    ∃ k : CharactersWithLocalConditions.Fld, NumberField k ∧ Nonempty (L ≃+* k) :=
  have f : L →ₐ[ℚ] CharactersWithLocalConditions.Qb := IsAlgClosed.lift
  have i : L ≃+* f.fieldRange := (AlgEquiv.ofInjectiveField f).toRingEquiv
  ⟨f.fieldRange, NumberField.of_ringEquiv _ _ i, ⟨i⟩⟩

theorem exists_deRhamRing (galois : AbelianCuspForms.GaloisFormAllNumberFields) (every : WeightOneSystems.EveryPlace)
    (corollary : ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k], WeightOneSystems.FontaineMazurWeightsZeroOne k) (p : ℕ) [Fact p.Prime] :
    ∃ P : DeRhamRing p, FontaineMazur P ∧ ConstituentsAreDeRham P := by
  obtain ⟨P, hP⟩ := Fontaine.exists_deRhamRing p
  refine ⟨P, fun L _ _ => ?_, fun L _ _ => ?_⟩ <;> obtain ⟨k, _, ⟨i⟩⟩ := exists_subfield L
  · exact FontaineMazurOver.of_ringEquiv galois i (Corollary.fontaineMazurOver hP every k (corollary k))
  · exact ConstituentsAreDeRhamOver.of_ringEquiv galois i (Corollary.constituentsAreDeRhamOver hP every k)

end MainClauses.AnabelianReciprocity.AnabelianReciprocityLaw.DeRham
