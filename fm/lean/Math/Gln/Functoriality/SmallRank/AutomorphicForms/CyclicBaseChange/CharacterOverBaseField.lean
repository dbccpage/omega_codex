import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.IsobaricSums
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.HeckeCharacter
open NumberField Filter
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryConverseTheorem.SolubleBaseChangeInduction
open AutomorphicRepresentationsGL hiding WBC
open WeilDeligneTheory CharactersWithLocalConditions AutomorphyLiftingStatement AutomorphicTensorProduct BaseChangeAndInduction
theorem exists_finite_order_character_separated_conjugates : ChiE := fun k _ _ bk M _ h gal => IsobaricSumExponents.chiE₀ k bk M h gal
theorem core : FieldX → TemperedIffHalfIntegral → WeakBaseChangeInfinitesimalCharacter → TemperedCyclicDescent → TemperedFromInduction → AIo → BaseChangeOfAutomorphicInduction → LocEx → Del109 → TensorProductLocalParameters.T4f → TensorProductLocalParameters.T4i → Core :=
  fun hF hP hI hT hB hA hC hL hD f i F K L _ _ _ le₁ le₂ sol π uπ r => by
    have get : ∀ B : Finset (AutomorphicTensorProduct.Pl F), HalfIntegralInfinityType {π} ∧ ∀ w, und le₁ w ∈ B → HalfIntegralSupportExponents {π} w := fun B => by
      obtain ⟨k, K₁, K₂, M, _, _, _, _, _, s₁, σ₁, η₁, C₁, s₂, σ₂, η₂, C₂, bk, tc, t₂, t, gal, sp₁, -⟩ :=
        hF F K L le₁ le₂ sol B
      have := IsobaricSumExponents.main hP hI hT hB hA hC hL hD f i bk C₁ C₂ tc t₂ t gal π uπ r
      exact ⟨this.1, fun w hw => this.2 w (sp₁ w hw)⟩
    exact ⟨(get ∅).1, fun w => (get {und le₁ w}).2 w (Finset.mem_singleton_self _)⟩
end UnitaryConverseTheorem.SolubleBaseChangeInduction
