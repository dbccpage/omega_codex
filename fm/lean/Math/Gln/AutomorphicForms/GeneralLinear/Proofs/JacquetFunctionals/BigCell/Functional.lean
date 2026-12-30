import Gln.AutomorphicForms.GeneralLinear.JacquetFunctionals.BruhatCellSections

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.BigCellFunctional
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.JacquetFunctionals

variable {𝕜 : Type} [RCLike 𝕜] {n : ℕ}

theorem main : BigCellBumpExtension → St_big1 := by
  intro h 𝕜 _ n L φ hφ
  obtain ⟨f, -, h2, -, h4⟩ := h 𝕜 n L (Fin 0 → ℝ) (fun p => φ p.2) ⟨hφ.1.comp contDiff_snd,
    HasCompactSupport.intro (K := Set.univ ×ˢ tsupport φ) (isCompact_univ.prod hφ.2) (fun p hp => image_eq_zero_of_notMem_tsupport (fun hm => hp ⟨Set.mem_univ _, hm⟩))⟩
  exact ⟨f 0, h2 0, fun x => h4 0 x⟩

end GeneralLinearForms.Proofs₂.BigCellFunctional
