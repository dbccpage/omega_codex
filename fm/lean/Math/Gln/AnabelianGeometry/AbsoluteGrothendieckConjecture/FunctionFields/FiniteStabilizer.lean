import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.TraceStatements
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FundamentalEquality
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.KummerExtensions.ConjugateValuationRings
import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.FunctionFields.FiniteStabilizer.RootsOfUnitySurjection

namespace AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
open AbsoluteGrothendieck.ResiduesAndForms.C.Res
open scoped IntermediateField
noncomputable section
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k] {F : Type} [Field F] [Algebra (RatFunc k) F]
  [FiniteDimensional (RatFunc k) F] [Algebra k F] [IsScalarTower k (RatFunc k) F]

theorem stab_fin {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E] [Algebra (RatFunc k) E]
    [FiniteDimensional (RatFunc k) E] [Algebra k E] [IsScalarTower k (RatFunc k) E] [IsScalarTower k F E]
    (W : Place k E) (V : Place k F) (h : W.1.comap (algebraMap F E) = V.1) {t : F} (ht : IsUnif V t)
    {s : E} (hs : IsUnif W s) :
    (ord W (algebraMap F E t)).toNat ∣ Module.finrank F E ∧
    (∀ σ : E ≃ₐ[F] E, (∀ z : E, z ∈ W.1 ↔ σ z ∈ W.1) → ∃ c : k, c ^ (ord W (algebraMap F E t)).toNat = 1 ∧
      W.1.valuation (σ s / s - algebraMap k E c) < 1) ∧
    (∀ σ : E ≃ₐ[F] E, (∀ z : E, z ∈ W.1 ↔ σ z ∈ W.1) → W.1.valuation (σ s / s - 1) < 1 → σ = 1) ∧
    ∀ c : k, c ^ (ord W (algebraMap F E t)).toNat = 1 → ∃ σ : E ≃ₐ[F] E, (∀ z : E, z ∈ W.1 ↔ σ z ∈ W.1) ∧
      W.1.valuation (σ s / s - algebraMap k E c) < 1 := by
  refine ⟨(card_placeDecompositionGroup h ht).2, fun σ hσ => ?_, fun σ hσ h1 => ?_, fun c hc => ?_⟩
  · obtain ⟨c, hc1, hc2⟩ := exists_hasValueAt_ratio_pow_eq_one h ht hs σ hσ
    exact ⟨c, hc1, (hasValueAt_iff_valuation_lt_one W _ _).mp hc2⟩
  · exact eq_one_of_hasValueAt_ratio_one hs σ hσ ((hasValueAt_iff_valuation_lt_one W _ _).mpr (by rwa [map_one]))
  · obtain ⟨σ, hσ, hv⟩ := exists_stabilisesPlace_of_pow_eq_one h ht hs c hc
    exact ⟨σ, hσ, (hasValueAt_iff_valuation_lt_one W _ _).mp hv⟩

end
end AbsoluteGrothendieck.FunctionFieldAdelesRiemannRoch
