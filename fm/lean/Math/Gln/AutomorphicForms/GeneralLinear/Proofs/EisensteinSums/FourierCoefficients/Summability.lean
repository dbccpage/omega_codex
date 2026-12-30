import Gln.AutomorphicForms.GeneralLinear.EisensteinSums.MirabolicFourierCoefficients
import Gln.AutomorphicForms.GeneralLinear.Proofs.ConverseTheoremPreliminaries.WhittakerSums.Convergence

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.Proofs₂.EisensteinFourierSummability
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.AdelicAnalysis GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.EisensteinSums GeneralLinearForms.Proofs₂.UnipotentCosetSumReindexing

theorem summable_norm_of_dense_iSup_tsum_ne_top {H ι : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] (a : ι → H → ℂ)
    (Ω : Set H) (hΩ : Ω ∈ 𝓝 (1 : H)) (S : Set H) (hS : Dense S)
    (hsum : ∀ g ∈ S, ∑' i, (⨆ o ∈ Ω, ‖a i (g * o)‖ₑ) ≠ ⊤) (h₀ : H) : Summable fun i => ‖a i h₀‖ := by
  have h1 : (1 : H) ∈ interior Ω := mem_interior_iff_mem_nhds.2 hΩ
  have hU : IsOpen {g : H | g⁻¹ * h₀ ∈ interior Ω} := isOpen_interior.preimage (by fun_prop)
  obtain ⟨g, hgU, hgS⟩ := hS.inter_open_nonempty _ hU ⟨h₀, by simpa using h1⟩
  have hs := hsum g hgS
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun i => ?_) (ENNReal.summable_toReal hs)
  have hle : ‖a i h₀‖ₑ ≤ ⨆ o ∈ Ω, ‖a i (g * o)‖ₑ := by
    refine le_trans ?_ (le_iSup₂ (f := fun o (_ : o ∈ Ω) => ‖a i (g * o)‖ₑ) (g⁻¹ * h₀) (interior_subset hgU))
    simp
  have := ENNReal.toReal_mono (ENNReal.ne_top_of_tsum_ne_top hs i) hle
  simpa using this

theorem main : ConverseTheoremPreliminaries.St_base → ConverseTheoremPreliminaries.St_L1 → ConverseTheoremPreliminaries.UnfoldingNonnegative → UnipotentCosetSumConverges := by
  intro hb hL hU k _ _ _ m c A hG hA h
  obtain ⟨σ, hd⟩ := dense hb hL hU c A hG hA
  refine summable_norm_of_dense_iSup_tsum_ne_top (fun (γ : RationalUnipotentCosets k m) h => A (rat γ.out * h)) (BoundedEntriesSet₂ 2) (hb.om k m).nhd _ hd ?_ h
  intro g hg htop
  simp only [Set.mem_setOf_eq, fs_rat hb, ENNReal.tsum_mul_right] at hg
  rw [htop, ENNReal.top_mul (by simp [Real.exp_pos])] at hg
  exact lt_irrefl _ hg

end GeneralLinearForms.Proofs₂.EisensteinFourierSummability
