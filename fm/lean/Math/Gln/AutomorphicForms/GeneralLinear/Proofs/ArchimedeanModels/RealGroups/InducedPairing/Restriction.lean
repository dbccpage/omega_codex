import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.PrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.FlatSections
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.IwasawaBounds
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.SmoothFunctions.LieDerivativeRules
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.HolomorphicFamilies
import Gln.AutomorphicForms.GeneralLinear.Proofs.JacquetFunctionals.HolomorphicSections.ExponentLists
import Gln.AutomorphicForms.GeneralLinear.Proofs.ArchimedeanWhittakerIntegrals.Iwasawa.Decomposition

open Filter Complex Matrix MeasureTheory

noncomputable section
namespace GeneralLinearForms.Proofs₂.InducedPairingRestriction
open GeneralLinearForms.SymmetricFunctions GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals GeneralLinearForms.ArchimedeanModels

theorem main : JacquetFunctionals.IwasawaModuliSmoothLog → ArchimedeanModels.St_res := by
  intro kiw 𝕜 _ n L L' hL φ hφ
  have k1 := GeneralLinearForms.Proofs₂.SmoothFunctionsOnGL.main
  have k1b := GeneralLinearForms.Proofs₂.LieDerivativeRules₂.main k1
  have k2 := GeneralLinearForms.Proofs₂.SmoothIwasawaBounds.main GeneralLinearForms.Proofs₂.ArchimedeanIwasawaDecomposition₂.main
  have lst := GeneralLinearForms.Proofs₂.JacquetExponentLists.main
  have flat := GeneralLinearForms.Proofs₂.HolomorphicFlatSections.main k1 k1b k2 kiw (GeneralLinearForms.Proofs₂.HolomorphicSectionFamilies.main k1 k1b) lst
  obtain ⟨F, -, -, hF, hv⟩ := flat 𝕜 n L (fun i => (L'.getD i 0).2 - (L.getD i 0).2) φ hφ
  refine ⟨F 1, ?_, fun o ho => ?_⟩
  · rw [(lst n (auxiliaryItem₄ L ((1 : ℂ) • fun i : Fin n => (L'.getD i 0).2 - (L.getD i 0).2)) 0 0 0 0).2.2.2.2.2.2 𝕜 L' ?_]
    · exact hF 1
    · intro i hi
      have := (lst n L ((1 : ℂ) • fun i : Fin n => (L'.getD i 0).2 - (L.getD i 0).2) 0 0 0).2.1 ⟨i, hi⟩
      rw [this]
      refine Prod.ext (hL ⟨i, hi⟩).symm ?_
      simp
  · have hu : Uni (1 : GL (Fin n) 𝕜) := by
      intro a b _
      simp [Matrix.one_apply]
    have hd : dg (1 : Fin n → 𝕜ˣ) = (1 : GL (Fin n) 𝕜) := by
      refine Units.ext ?_
      simp [dg]
    have := hv 1 1 1 o hu ho
    rw [hd, one_mul, one_mul] at this
    rw [this]
    simp [mp, md]

end GeneralLinearForms.Proofs₂.InducedPairingRestriction
