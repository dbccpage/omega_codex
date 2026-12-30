import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.EigenformParameter
import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.ClassicalNewformParameters.InducedCharacters

open GaussianFoundations LanglandsGroupTheory

namespace GeneralLinearForms.ClassicalNewforms

theorem s_base : St_base := by
  obtain ⟨L₀, _, _, ⟨Θ⟩, hE⟩ := LanglandsGroupTheory.Main.equipped_exists
  obtain ⟨Z, N, hA⟩ := (LanglandsGroupTheory.Main.theorem4 L₀ Θ).2
  obtain ⟨L, _, _, _, S, hE, -, nm⟩ := FiniteCoverTheory.Join.exists_stage hE hA
  have := S.ground.large
  obtain ⟨ι, j, κ, Sp, m, cq, e, je⟩ := EpsilonFactors₂.one L Z S hE
  have := NumberField.of_ringEquiv _ _ (IntermediateField.botEquiv ℚ GaussianFoundations.Motives.Qbar).symm.toRingEquiv
  obtain ⟨Λ, -⟩ := nm ℚ ⊥ (IntermediateField.botEquiv ℚ _).toRingEquiv
  refine ⟨⟨Z, _, ι, j, ⟨κ, Sp, m⟩, cq, S.T.galois, S.T.toFrobenius.5, fun p => (e p).toRatAlgHom,
    fun p g => AlgEquiv.ext fun a => (e p).injective ((je p g a).trans (QuaternionForms.Weil.Numbers.res_apply (e p).toRatAlgHom g.1 a).symm),
    RationalAutomorphy.form Λ hE S.absolute, fun E _ _ => ?_, fun E _ _ H => ?_, RationalAutomorphy.aut Λ hE S.absolute⟩⟩
  · obtain ⟨Λ, h⟩ := nm E E (.refl _)
    exact RationalAutomorphy.zeta _ E Λ h.1
  · have := NumberField.of_ringEquiv _ _ (IntermediateField.liftAlgEquiv (IntermediateField.fixedField H)).toRingEquiv
    obtain ⟨Λ, h⟩ := nm _ (IntermediateField.lift (IntermediateField.fixedField H)) (.refl _)
    exact RationalAutomorphy.exists_functionalEquation_induced_character _ E hE S.T.toFrobenius.5 H Λ fun z => (h.1 z).trans (RationalAutomorphy.mem_iff E H _)

end GeneralLinearForms.ClassicalNewforms
