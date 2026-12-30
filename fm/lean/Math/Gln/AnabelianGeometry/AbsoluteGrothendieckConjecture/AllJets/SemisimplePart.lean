import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.AllJets.FunctionStatements

namespace AbsoluteGrothendieck.DepthThreeToAllJets.SemisimplePart₂
open AbsoluteGrothendieck.DepthThreeToAllJets

theorem semisimplePartExists_holds : SemisimplePartExists := by
  intro K N _ _ _ T
  classical
  show IsSemisimplePart₂ T (Classical.epsilon (IsSemisimplePart₂ T))
  apply Classical.epsilon_spec
  let E : K → Submodule K N := fun k => T.maxGenEigenspace k
  have hind : iSupIndep E := Module.End.independent_maxGenEigenspace T
  let Φ : (Π₀ k, E k) →ₗ[K] N := DFinsupp.lsum ℕ fun k => (E k).subtype
  let ψ : (Π₀ k, E k) →ₗ[K] N := DFinsupp.lsum ℕ fun k => k • (E k).subtype
  obtain ⟨g, hg⟩ := Φ.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hind.dfinsupp_lsum_injective)
  refine ⟨ψ ∘ₗ g, fun k f hf => ?_⟩
  have h1 : Φ (DFinsupp.single k ⟨f, hf⟩) = f := by simp [Φ]
  have h2 : g f = DFinsupp.single k ⟨f, hf⟩ := by
    conv_lhs => rw [← h1]
    rw [← LinearMap.comp_apply, hg, LinearMap.id_apply]
  simp [h2, ψ]

end AbsoluteGrothendieck.DepthThreeToAllJets.SemisimplePart₂
