import Gln.AutomorphicForms.GeneralLinear.ArchimedeanRankinSelberg.ParabolicInduction

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.Proofs₂.FunctionalEquationInduction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker GeneralLinearForms.ArchimedeanRankinSelberg

theorem main : ArchimedeanWhittakerIntegrals.St_kl → ArchimedeanWhittakerIntegrals.UnitsConvolutionRules → St_smear → WeakEquationParabolicInduction → St_up := by
  intro hkl hcv hsm hupk 𝕜 _ _ _ μ hμ i l L₁ L₂ φ hLG hinv h1 h2
  obtain ⟨c, -, K⟩ := hkl 𝕜 μ hμ.1
  refine ⟨hLG, fun w k₀ hk₀ => ?_⟩
  have A := K w k₀ hk₀ (L₁ ++ L₂)
  refine hsm 𝕜 μ hμ _ _ _ φ _ _ hLG A.1 A.2.1 fun k hk => ?_
  have hkk : IsRapidDecayAtZeroAndInfinity (cvU μ k k₀) := (hcv 𝕜 μ hμ.1 k k₀ hk hk₀).2.1
  have A2 := K w k₀ hk₀ L₂
  have A1 := K w k hk L₁
  have e1 := A.2.2.2.2.2 k hk
  have e2 := (K w _ hkk L₁).2.2.2.2.1 L₂
  have e3 := A2.2.2.2.2.2 k hk
  have cL := (hcv 𝕜 μ hμ.1 k _ hk A2.1).2.2.1
  have cR := (hcv 𝕜 μ hμ.1 k _ hk A2.2.1).2.2.1
  have e4L := (A1.2.2.2.2.2 _ A2.1).1
  have e4R := (A1.2.2.2.2.2 _ A2.2.1).2
  have dL := (hcv 𝕜 μ hμ.1 _ _ A2.1 A1.1).2.2.1
  have dR := (hcv 𝕜 μ hμ.1 _ _ A2.2.1 A1.2.1).2.2.1
  have EL' : cvU μ k (leftListKernel μ w k₀ (L₁ ++ L₂)) = cvU μ (leftListKernel μ w k L₁) (leftListKernel μ w k₀ L₂) := by
    rw [← e1.1, e2.1, e3.1, cL, e4L, dL]
  have ER' : cvU μ k (rightListKernel μ w k₀ (L₁ ++ L₂)) = cvU μ (rightListKernel μ w k L₁) (rightListKernel μ w k₀ L₂) := by
    rw [← e1.2, e2.2, e3.2, cR, e4R, dR]
  rw [EL', ER']
  exact hupk 𝕜 μ hμ i l φ _ _ _ _ A1.1 A1.2.1 A2.1 A2.2.1 hLG hinv (fun m₂ g => (h1 m₂ g).2 w k hk) (fun m₁ g => (h2 m₁ g).2 w k₀ hk₀)

end GeneralLinearForms.Proofs₂.FunctionalEquationInduction
