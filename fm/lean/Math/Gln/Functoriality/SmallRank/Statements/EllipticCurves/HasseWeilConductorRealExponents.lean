import Gln.Functoriality.SmallRank.Statements.EllipticCurves.HasseWeilConductor
open NumberField Complex
noncomputable section
namespace TotallyRealModularity
variable {F : Type} [Field F] [NumberField F] (W : WeierstrassCurve F)
def HasseWeilCond' : Prop := ∃ (L Λ : ℂ → ℂ) (f : IsDedekindDomain.HeightOneSpectrum (𝓞 F) → ℝ) (w : ℂ),
  Differentiable ℂ L ∧ Differentiable ℂ Λ ∧ (w = 1 ∨ w = -1) ∧ (Function.support f).Finite ∧
  (∀ v, Good W v → f v = 0) ∧
  (∀ v, (minEq W v).HasMultiplicativeReduction (v.adicCompletionIntegers F) → f v = 1) ∧
  (∀ v, (minEq W v).HasAdditiveReduction (v.adicCompletionIntegers F) → (6 : 𝓞 F) ∉ v.asIdeal → f v = 2) ∧
  (∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s) ∧
  (∀ s : ℂ, 0 < s.re → Λ s = (((discr F).natAbs ^ 2 * ∏ᶠ v, (q v : ℝ) ^ f v : ℝ) : ℂ) ^ (s / 2) *
    Gammaℂ s ^ Module.finrank ℚ F * L s) ∧ ∀ s, Λ (2 - s) = w * Λ s
def HasseWeilConductorAwaySix : Prop := ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (W : WeierstrassCurve F) [W.IsElliptic],
  HasseWeilCond' W
end TotallyRealModularity
