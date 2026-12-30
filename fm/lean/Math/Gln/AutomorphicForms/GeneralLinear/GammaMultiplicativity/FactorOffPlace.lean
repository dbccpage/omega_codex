import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.PreparedPair

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

def ComplementaryFactorProperties : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n r : ℕ) (c : k) (Φ : G k n → ℂ) w κ, HasModerateGrowthOfOrder r Φ → IsInvariantRationalUnipotentFromRow n Φ → WhittakerFactorsAtPlace₂ v c Φ w κ → w 1 ≠ 0 →
  Continuous κ ∧ (∀ g g', glInfiniteComponent g = glInfiniteComponent g' → (∀ u ≠ v, gv u g = gv u g') → κ g = κ g') ∧
  (∀ y g, Uni y → κ (y * g) = psi (algebraMap k _ c * (sup 0 y - ev v (pv v (sup 0 y)))) * κ g) ∧
  ∀ M, Lev Set.univ M Φ → ∀ y g, glInfiniteComponent y = 1 → (∀ u ≠ v, gv u y ∈ KO u n ∧ ∀ a b, ‖((gv u y).val - 1) a b‖ ≤ ‖pv u M.val‖) → κ (g * y) = κ g
def OperatorsPassToComplementaryFactor : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (v : Pl k) (n r : ℕ) (c : k) (S' : Finset (Pl k)) (ν : Measure (GL (Fin n) (EE k))) [ν.IsHaarMeasure] (κi : GL (Fin n) (EE k) → ℂ)
  (μ : G k n →₀ ℂ) (Φ : G k n → ℂ) w κ, 0 < n → v ∉ S' → HasModerateGrowthOfOrder r Φ → KDf r ν κi → (∀ y ∈ μ.support, IsTrivialOffPlaces S' y) → WhittakerFactorsAtPlace₂ v c Φ w κ →
  WhittakerFactorsAtPlace₂ v c (act μ (cvE ν κi Φ)) w (act μ (cvE ν κi κ)) ∧ ∀ z, glInfiniteComponent z = 1 → (∀ u ∈ S', gv u z = 1) → (∀ g, κ (g * z) = κ g) → ∀ g, act μ (cvE ν κi κ) (g * z) = act μ (cvE ν κi κ) g
def ExistsCutoffOperatorAndModulus : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (c : k) (S' : Finset (Pl k)) (M₀ : (Ad k)ˣ), 0 < m → c ≠ 0 → IsModulus₂ S' M₀ →
  (∀ u ∈ S', ∀ x : u.adicCompletion k, ‖x‖ ≤ ‖pv u M₀.val‖ → psi (algebraMap k _ c * ev u x) = 1) →
  ∃ (μ : G k (m + 1) →₀ ℂ) (M : (Ad k)ˣ), IsModulus₂ S' M ∧ (∀ y ∈ μ.support, IsTrivialOffPlaces S' y) ∧ ∀ Λ : G k (m + 1) → ℂ, Lev S' M₀ Λ → IsPartialWhittakerType c S' 0 Λ → ∀ (h : G k m) (x : G k (m + 1)), IsTrivialOffPlaces S' h → Ofs S' x →
    (act μ Λ (up m.le_succ h * x) = 0 ∨ ∃ b η : G k m, Uni b ∧ IsTrivialOffPlaces S' b ∧ Near S' 0 M₀ η ∧ h = b * η ∧ act μ Λ (up m.le_succ h * x) = psi (algebraMap k _ c * sup 0 b) * Λ x) ∧
    (Near S' 0 M h → Near S' 0 M₀ h ∧ act μ Λ (up m.le_succ h * x) = Λ x)
def AdelicIwasawaSplitting : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (S' : Finset (Pl k)) (h : G k m), (∀ u ∉ S', NK u h) → ∃ y hS k₀ : G k m, Uni y ∧ glInfiniteComponent y = 1 ∧ (∀ u ∈ S', gv u y = 1) ∧
  IsTrivialOffPlaces S' hS ∧ glInfiniteComponent k₀ = 1 ∧ (∀ u ∈ S', gv u k₀ = 1) ∧ (∀ u, gv u k₀ ∈ KO u m) ∧ y * h = jE (glInfiniteComponent h) * hS * k₀
def ExistsSmallModulus : Prop := ∀ (k : Type) [Field k] [NumberField k] (S' : Finset (Pl k)) (t : ∀ u : Pl k, u.adicCompletion k), (∀ u, t u ≠ 0) → ∃ M₀ : (Ad k)ˣ, IsModulus₂ S' M₀ ∧ ∀ u ∈ S', ‖pv u M₀.val‖ ≤ ‖t u‖
def ExistsRadiusNearIdentityValue : Prop := ∀ (k : Type) [Field k] [NumberField k] (n m : ℕ) (K : GL (Fin n) (EE k) → ℂ) (K' : GL (Fin m) (EE k) → ℂ), Continuous K → Continuous K' → K 1 ≠ 0 → K' 1 ≠ 0 →
  ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 / 2 ∧ (∀ σ, ‖σ.val - 1‖ ≤ ε → ‖K' σ / K' 1 - 1‖ ≤ 1 / 8) ∧
  ∀ (ν : Measure (GL (Fin n) (EE k))) (β : GL (Fin n) (EE k) → ℝ), Measurable β → (∀ x, 0 ≤ β x) → (∀ x, β x ≠ 0 → ‖x.val - 1‖ ≤ ε) → ∫ x, β x ∂ν = 1 → ‖(∫ x, K x * β x ∂ν) / K 1 - 1‖ ≤ 1 / 8
def BallOfRadiusHalfInclusion : Prop := ∀ (k : Type) [Field k] [NumberField k] (m : ℕ) (o : G k m), ‖(glInfiniteComponent o).val - 1‖ ≤ 1 / 2 → (∀ u, gv u o ∈ KO u m) → o ∈ (BoundedEntriesSet₂ 2 : Set (G k m))

end GeneralLinearForms.GammaMultiplicativity
