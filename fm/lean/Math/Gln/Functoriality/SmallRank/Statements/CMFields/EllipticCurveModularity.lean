import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
open NumberField
open scoped Classical
noncomputable section
namespace ModularityOverCMFields
variable {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K)
def IsCuspModular : Prop := ∃ f : RamanujanSelberg.Form K, f.n = 2 ∧ (∀ τ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {1 / 2, -1 / 2}) ∧
  ∀ v, TotallyRealModularity.Good W v → ∃ α β : ℂ, RamanujanSelberg.Sat v f.φ {α, β} ∧ α * β = 1 ∧ (√(TotallyRealModularity.q v) : ℝ) * (α + β) = TotallyRealModularity.a W v
def TwoChars : Prop := ∃ f f' : RamanujanSelberg.Form K, f.n = 1 ∧ f'.n = 1 ∧
  (∀ τ, ∃ s t : ℂ, RamanujanSelberg.HasInfinitesimalCharacter τ f.φ {s} ∧ RamanujanSelberg.HasInfinitesimalCharacter τ f'.φ {t} ∧ ({s, t} : Multiset ℂ) = {1 / 2, -1 / 2}) ∧
  ∀ v, TotallyRealModularity.Good W v → ∃ α β : ℂ, RamanujanSelberg.Sat v f.φ {α} ∧ RamanujanSelberg.Sat v f'.φ {β} ∧ α * β = 1 ∧
    (√(TotallyRealModularity.q v) : ℝ) * (α + β) = TotallyRealModularity.a W v
def Main : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  (IsCuspModular W ∨ TwoChars W) ∧ TotallyRealModularity.HasseWeil W ∧ (¬ TotallyRealModularity.IsOfCMType W → ¬ TwoChars W → TotallyRealModularity.SatoTate W)
def ModularityOverCMViaEndomorphismRing : Prop := ∀ (K : Type) [Field K] [NumberField K] [IsCMField K] (W : WeierstrassCurve K) [W.IsElliptic],
  EllipticTateModule.IsModular W ∧ TotallyRealModularity.HasseWeil W ∧ (¬ EllipticTateModule.HasComplexMultiplication₂ W → IsCuspModular W ∧ TotallyRealModularity.SatoTate W)
end ModularityOverCMFields
