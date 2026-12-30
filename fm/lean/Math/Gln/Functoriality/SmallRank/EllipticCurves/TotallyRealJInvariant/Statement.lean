import Gln.Functoriality.SmallRank.Statements.EllipticCurves.ComplexMultiplicationModularity
open NumberField IsDedekindDomain
noncomputable section
namespace CyclicBaseChange
section
variable (F : Type) {K : Type} [Field F] [NumberField F] [Field K] [NumberField K] [Algebra F K] (W : WeierstrassCurve K)
def GoodUnr (v : HeightOneSpectrum (𝓞 K)) : Prop := TotallyRealModularity.Good W v ∧ v.asIdeal.ramificationIdx (𝓞 F) = 1
def ModularUnr : Prop := ∃ S : RamanujanSelberg.RealIsobaricSum K, S.rank = 2 ∧ S.Unitary ∧ (∀ τ, S.HasIsobaricInfinitesimalCharacter τ {1 / 2, -1 / 2}) ∧
  ∀ v, GoodUnr F W v → ∃ α β : ℂ, S.HasIsobaricSatakeParameters v {α, β} ∧ α * β = 1 ∧ (√(TotallyRealModularity.q v) : ℝ) * (α + β) = TotallyRealModularity.a W v
def EntireUnr : Prop := ∀ S : Finset (HeightOneSpectrum (𝓞 K)), (∀ v ∉ S, GoodUnr F W v) → ∃ L : ℂ → ℂ, Differentiable ℂ L ∧
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (fun v : {v // v ∉ S} =>
    (1 - TotallyRealModularity.a W v * (TotallyRealModularity.q v.1 : ℂ) ^ (-s) + (TotallyRealModularity.q v.1 : ℂ) ^ (1 - 2 * s))⁻¹) (L s)
end
def TotallyRealJModularityAnyField : Prop := ∀ (F K : Type) [Field F] [NumberField F] [IsTotallyReal F] [Field K] [NumberField K] [Algebra F K]
  (W : WeierstrassCurve K) [W.IsElliptic], W.j ∈ Set.range (algebraMap F K) → ModularUnr F W ∧ EntireUnr F W ∧
    ∃ L : ℂ → ℂ, Meromorphic L ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = W.LSeries s
def RationalEllipticCurveModularityAnyField : Prop := ∀ (K : Type) [Field K] [NumberField K] (E : WeierstrassCurve ℚ) [E.IsElliptic],
  ModularUnr ℚ (E.baseChange K) ∧ EntireUnr ℚ (E.baseChange K)
end CyclicBaseChange
