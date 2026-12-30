import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
open NumberField Filter
noncomputable section
namespace BaseChangeAndModularityGL2.AdmissibleFields₂
def IsModularAlmostEverywhere {K : Type} [Field K] [NumberField K] (W : WeierstrassCurve K) : Prop :=
  ∃ S : RamanujanSelberg.RealIsobaricSum K, S.rank = 2 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, -1 / 2}) ∧
    ∀ᶠ v in cofinite, ∃ α β : ℂ, S.HasIsobaricSatakeParameters v {α, β} ∧ α * β = 1 ∧ (√(TotallyRealModularity.q v) : ℝ) * (α + β) = TotallyRealModularity.a W v
def EllQuad : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K]
  (W : WeierstrassCurve K) [W.IsElliptic], Module.finrank F K = 2 →
  IsModularAlmostEverywhere W ∧ ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s
end BaseChangeAndModularityGL2.AdmissibleFields₂
