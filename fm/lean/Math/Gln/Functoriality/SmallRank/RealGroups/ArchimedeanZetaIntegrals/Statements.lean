import Gln.Functoriality.SmallRank.RealGroups.ArchimedeanWhittaker.RealComplexStatement
open NumberField Matrix MeasureTheory Filter Topology Set
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace UnitaryWhittaker.A
open AutomorphicRepresentationsGL RankinSelbergTheory ArchimedeanWhittakerTheory ArchimedeanWhittakerTheory.R
def ArchB2 : Prop := ∀ (K : Type) [Field K] [NumberField K] (n : ℕ) e l (k : RP K → Fin (n + 1) → ℕ) (c : Par K (n + 1)) (α : ℝ)
  (ω : Hecke K), 0 < n → UHe ω → IsDiscreteSeriesBlockData k → (∀ w (i j : Fin (n + 1)), 0 < k w i → j.val = i.val + 1 → (e w i + e w j + k w i + 1) % 2 = 0) →
  (∀ i, (∀ w, |((cn k c).1 w i).re| ≤ α) ∧ ∀ w, |(c.2 w i).re| ≤ α) → α < 1 / 2 →
  (∀ z : IdeleGroup₃ K, (ω.χ (z.1, 1) : ℂ) = cZ e l (bp k c) z) → ∃ 𝒲, TotallyRealFunctoriality.WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp K (Fin n)), ρ.Unitary → TotallyRealFunctoriality.TpA ρ → ∃ e' u' l' z' g, Ind ρ e' u' l' z' ∧
    BaseChangeAndInduction.MeromorphicEq g (TateGammaProduct e l (bp k c) e' l' (u', z')) ∧ TotallyRealFunctoriality.ArchFE 𝒲 ρ α g ∧
    ContinuousOn g {s | α < s.re ∧ s.re < 1 - α}
def ArchC2 : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyComplex k] (n : ℕ) (l : CP k → Fin (n + 1) → ℤ)
  (z : CP k → Fin (n + 1) → ℂ) (α : ℝ) (ω : Hecke k), 0 < n → UHe ω → (∀ w i, |(z w i).re| ≤ α) → α < 1 / 2 →
  (∀ w x, (ω.co w x : ℂ) = chC (∑ i, l w i) (∑ i, z w i) x) → ∃ (𝒲 : _) (c : ℂ), c ≠ 0 ∧ TotallyRealFunctoriality.WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp k (Fin n)) e' u' l' z', ρ.Unitary → TotallyRealFunctoriality.TpA ρ → Ind ρ e' u' l' z' → ∃ g, TotallyRealFunctoriality.ArchFE 𝒲 ρ α g ∧
    ContinuousOn g {s | α < s.re ∧ s.re < 1 - α} ∧
    BaseChangeAndInduction.MeromorphicEq g fun s => c * ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i + l' w j) (z w i + z' w j) s
def ArchR2 : Prop := ∀ (k : CharactersWithLocalConditions.Fld) [NumberField k] [IsTotallyReal k] (m n : ℕ) (l : RP k → Fin m → ℤ) (z : RP k → Fin m → ℂ)
  (α : ℝ) (ω : Hecke k), 0 < n → n + 1 = 2 * m → UHe ω → (∀ w i, |(z w i).re| ≤ α) → α < 1 / 2 →
  (∀ w x, (ω.re w x : ℂ) = chR (∑ i, ((l w i).natAbs + 1)) (2 * ∑ i, z w i) x) → ∃ (𝒲 : _) (c : ℂ), c ≠ 0 ∧ TotallyRealFunctoriality.WhittakerFamily (n := n) ω 𝒲 ∧
  ∀ (ρ : Cusp k (Fin n)) e' u' l' z', ρ.Unitary → TotallyRealFunctoriality.TpA ρ → Ind ρ e' u' l' z' → ∃ g, TotallyRealFunctoriality.ArchFE 𝒲 ρ α g ∧
    ContinuousOn g {s | α < s.re ∧ s.re < 1 - α} ∧
    BaseChangeAndInduction.MeromorphicEq g fun s => c * ∏ w, ∏ i, ∏ j, BaseChangeAndInduction.gC (l w i) (z w i + u' w j) s
end UnitaryWhittaker.A
