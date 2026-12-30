import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.ShortFixedVectors
import Gln.AbelianVarieties.PadicPeriodBound.HeightLimitLattices.TorsionCongruence.GeneralShortFixedVectors
import Gln.AbelianVarieties.MumfordTate.TateForms.GaloisRepresentations.MumfordTateGroup.Defs

namespace HeightLimitLattices

theorem coreGen : MumfordTateTateForms.CoreGen := by
  intro K _ hi n X l l' hl hl' hT m s Ψ hΨ hψ b δ hδ
  obtain ⟨A, ⟨d⟩⟩ := base
  obtain ⟨a₀, h⟩ := coreGen_of (oneLevelDataStatement_of_partitionSystem partitionSystemStatement_holds heightLimitLattices_lemma1 shiftedSumNormUpperBound_holds endStmt)
    (limit_inequality (limitConeSystem_exists head) tower_operator_laws) A d K hi n X l l' hl hl' hT m s Ψ hΨ
    (fun N hN γ j => congrFun (hψ N hN γ) j) b δ hδ
  exact ⟨a₀, fun a ha e he hs γ => funext (h a ha e (fun γ j => congrFun (he γ) j) hs γ)⟩

end HeightLimitLattices
