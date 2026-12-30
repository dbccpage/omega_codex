import Gln.AutomorphicForms.GeneralLinear.ArchimedeanModels.CapelliZetaIntegrals

open Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped Classical ComplexConjugate ENNReal Topology SchwartzMap

noncomputable section
namespace GeneralLinearForms.ArchimedeanModels
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ArchimedeanWhittaker

def MellinRatioRecursion : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ) (l l' : Multiset ℂ) kL kR,
  μ.IsAddHaarMeasure → LG j w → w ≠ 0 → IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → FEk μ j kL kR w → InfAt j w l → HasConjugateInfinitesimalCharacter j w l' → ∀ x : CharacterEntry,
  UnitsMellinTransform μ kL (x + (0, 2 / (dd 𝕜 : ℂ))) * (l.map (rA 𝕜 x + ·)).prod * (l'.map (rB 𝕜 (x + e1 𝕜) + ·)).prod * UnitsMellinTransform μ kR x = (2 * Real.pi * I) ^ (2 * n) * UnitsMellinTransform μ kR (x + (0, 2 / (dd 𝕜 : ℂ))) * UnitsMellinTransform μ kL x
def MellinRatioVerticalStripGrowth : Prop := ∀ (𝕜 : Type) [RCLike 𝕜] [MeasurableSpace 𝕜] [BorelSpace 𝕜] (μ : Measure 𝕜) (n : ℕ) (H : Type) [Group H] (j : GL (Fin n) 𝕜 →* H) (w : H → ℂ), IsSelfDualMeasure μ → LG j w → w ≠ 0 →
  ∃ σ₀ : ℝ, ∀ (a b : ℝ), σ₀ < a → ∃ M : ℕ, ∀ kL kR, IsRapidDecayAtZeroAndInfinity kL → IsRapidDecayAtZeroAndInfinity kR → FEk μ j kL kR w → ∀ i : ℤ, ∃ C, ∀ s : ℂ, a ≤ s.re → s.re ≤ b → ‖UnitsMellinTransform μ kR (i, s)‖ ≤ C * (1 + |s.im|) ^ M * ‖UnitsMellinTransform μ kL (i, s)‖

end GeneralLinearForms.ArchimedeanModels
