import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.Statement
open NumberField Complex
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
def HasseWeilFull : Prop := ∃ (L Λ : ℂ → ℂ) (A : ℝ) (w : ℂ), Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ 0 < A ∧
  (w = 1 ∨ w = -1) ∧ (∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s) ∧
  (∀ s : ℂ, 0 < s.re → Λ s = (A : ℂ) ^ (s / 2) * Gammaℂ s ^ Module.finrank ℚ F * L s) ∧ ∀ s, Λ (2 - s) = w * Λ s
def IsJIntegralAt₂ (v : IsDedekindDomain.HeightOneSpectrum (𝓞 F)) : Prop := v.valuation F (W.c₄ ^ 3 / W.Δ) ≤ 1
def HasseWeilPotentiallyGoodReduction : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  (∀ v, IsJIntegralAt₂ W v) → HasseWeilFull W
def HasseWeilTotallyReal : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  HasseWeilFull W
end TotallyRealModularity
