import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Birational.SubnormalStatements
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.Part07.Part02

namespace ProPGrothendieck.Birational₂

theorem liftingStatement_holds : ValuationPreservingExtension := by
  intro Ω _ _ _ E _ V σ _ h
  have : IsAlgClosure E Ω := ⟨inferInstance, inferInstance⟩
  have : IsGalois E Ω := {}
  obtain ⟨g, hg⟩ := FinitelyGeneratedFields.exists_algEquiv_conj_valuationSubring_of_comap_eq₂ (F := E) V (V.comap (σ : Ω →+* Ω)) (ValuationSubring.ext _ _ fun a : E => (h a.1 a.2).symm)
  exact ⟨g.toRingEquiv.trans σ, hg, fun x hx => congrArg σ (g.commutes ⟨x, hx⟩)⟩

end ProPGrothendieck.Birational₂
