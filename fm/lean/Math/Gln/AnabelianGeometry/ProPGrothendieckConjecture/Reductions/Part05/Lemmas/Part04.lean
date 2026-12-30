import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Reductions.Part05.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Reciprocity.FrobeniusExistence

noncomputable section
open NumberField
namespace ProPGrothendieck.GrothendieckReductions.S
theorem thirdReduction_holds : FE := by
  intro K _ v
  have : IsAlgClosure K Qa := ⟨inferInstance, ⟨fun x => ((AlgebraicClosure.isAlgebraic ℚ).isAlgebraic x).tower_top K⟩⟩
  have := v.isMaximal
  obtain ⟨P, m, e⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 Qa) v.asIdeal (by
    rw [(RingHom.injective_iff_ker_eq_bot (algebraMap (𝓞 K) (𝓞 Qa))).1 (RingOfIntegers.algebraMap.injective K Qa)]; exact bot_le)
  obtain ⟨g, hg⟩ := MeasureValuedCocycles.exists_frobenius_of_isMaximal (K := K) P m
  exact ⟨P, ⟨g.restrictScalars ℚ, fun x => g.commutes x⟩, ⟨m, e⟩, fun x => e ▸ hg x⟩
end ProPGrothendieck.GrothendieckReductions.S
