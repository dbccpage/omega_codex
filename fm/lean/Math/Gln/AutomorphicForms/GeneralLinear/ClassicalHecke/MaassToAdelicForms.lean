import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.AdelicLevelFunctions

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory
open scoped ComplexConjugate Classical MatrixGroups Topology

noncomputable section
namespace GeneralLinearForms.ClassicalHecke
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.ClassicalMaassForms

def HeckeEigenformsSpanFiniteDim : Prop := ∀ (k : Type) [Field k] [NumberField k] [AdeleTopologyProperties k] (m : ℕ) (_ : 0 < m) M (E : Submodule ℂ (AdelicBoundedContinuous k m)), FiniteDimensional ℂ E → IsModulus₂ Set.univ M → (∀ φ ∈ E, IsBoundedCuspidalOfLevel M φ) →
  (∀ φ ∈ E, (∀ z, RankinSelbergDefinitions.RightTranslationOperator₂ (blockScalarDiagonal m z) φ ∈ E) ∧ ∀ v ϖ, ‖pv v M.val‖ = 1 → Unif v ϖ → ∀ i ≤ m, ∃ ψ ∈ E, ⇑ψ = hecke v (blockScalarDiagonal i ϖ) φ) →
  E ≤ Submodule.span ℂ {φ | φ ∈ E ∧ IsCuspForm (⇑φ : G k m → ℂ) ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑φ : G k m → ℂ) a}
def StableSpaceSpannedByEigenforms : Prop := ∀ (k : Type) [Field k] [NumberField k] [IsTotallyReal k] [AdeleTopologyProperties k] (n : ℕ) M (P : Submodule ℂ (G k n → ℂ)) (Φ : AdelicBoundedContinuous k n), 0 < n → IsModulus₂ Set.univ M → IsStableUnderCentreAndUnramified M P →
  ∀ U ∈ 𝓝 (1 : G k n), (∀ φ : AdelicBoundedContinuous k n, IsBoundedCuspidalOfLevel M φ → (⇑φ : G k n → ℂ) ∈ P → ∀ y ∈ U, n2 (fun g => φ (g * y) - φ g) ≤ n2 (⇑φ : G k n → ℂ)) → IsBoundedCuspidalOfLevel M Φ → (⇑Φ : G k n → ℂ) ∈ P →
  Φ ∈ Submodule.span ℂ {φ : AdelicBoundedContinuous k n | IsBoundedCuspidalOfLevel M φ ∧ (⇑φ : G k n → ℂ) ∈ P ∧ IsCuspForm (⇑φ : G k n → ℂ) ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑φ : G k n → ℂ) a}
def MaassFormAdelicFunction : Prop := ∀ [AdeleTopologyProperties ℚ] (n N : ℕ) (χ : DirichletCharacter ℂ N) l (φ : GL (Fin (n + 1)) ℝ → ℂ) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ), IsMaassCuspFormGammaZero χ l φ → ∃ (M : (Ad ℚ)ˣ) (Φ : G ℚ (n + 1) → ℂ), IsModulus₂ Set.univ M ∧ (∀ v, pv v M.val = N) ∧
  IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ ∧ HasNebentypusLevel χ Φ ∧ ∀ x : GL (Fin (n + 1)) ℝ, 0 < x.val.det → Φ (infinitePlaceEmbedding _ e x) = φ x
def AdelicMaassEigenformCombination : Prop := ∀ [AdeleTopologyProperties ℚ] (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) M l (Φ : G ℚ (n + 1) → ℂ), IsModulus₂ Set.univ M → (∀ v, pv v M.val = N) → l.sum = 0 → IsAdelicMaassFunction (infinitePlaceEmbedding _ e) M l Φ → HasNebentypusLevel χ Φ →
  ∃ (s : Set (AdelicBoundedContinuous ℚ (n + 1))) (Φ' : AdelicBoundedContinuous ℚ (n + 1)), ⇑Φ' = Φ ∧ Φ' ∈ Submodule.span ℂ s ∧ ∀ ψ ∈ s, IsCuspForm (⇑ψ : G ℚ (n + 1) → ℂ) ∧ Lev Set.univ M ψ ∧ HasNebentypusLevel χ ψ ∧ IsSpecialOrthogonalInvariant (infinitePlaceEmbedding _ e) ψ ∧ InfAt (infinitePlaceEmbedding _ e) ψ l ∧
    ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑ψ : G ℚ (n + 1) → ℂ) a
def HeckeActionOnEigenformCombination : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (M : (Ad ℚ)ˣ) (s : Set (AdelicBoundedContinuous ℚ (n + 1))) (Φ : AdelicBoundedContinuous ℚ (n + 1)) (φ : GL (Fin (n + 1)) ℝ → ℂ),
  (∀ ψ ∈ s, IsLevelFunctionWithCharacter χ M ψ ∧ ∀ u, ‖pv u M.val‖ = 1 → ∃ a, Sat u (⇑ψ : G ℚ (n + 1) → ℂ) a ∧ (0 : ℂ) ∉ a) → Φ ∈ Submodule.span ℂ s → (∀ x : GL (Fin (n + 1)) ℝ, 0 < x.val.det → Φ (infinitePlaceEmbedding _ e x) = φ x) → (∃ x : GL (Fin (n + 1)) ℝ, 0 < x.val.det ∧ φ x ≠ 0) →
  ∃ ψ ∈ s, ∃ (a : Pl ℚ → Multiset ℂ) (b : ℕ → Multiset ℂ), (∀ u, ‖pv u M.val‖ = 1 → Sat u (⇑ψ : G ℚ (n + 1) → ℂ) (a u)) ∧ (∀ (p : ℕ) v, p.Prime → q v = p → ¬ p ∣ N → b p = (a v).map (·⁻¹)) ∧ ∀ m c, HeckeEigen χ m φ c → c = muT χ b m
def InverseSatakeHeckeBound : Prop := ∀ (f : Form ℚ) (N : ℕ) (χ : DirichletCharacter ℂ N) (a : Pl ℚ → Multiset ℂ) (b : ℕ → Multiset ℂ), N ≠ 0 → (∀ v, ‖(N : v.adicCompletion ℚ)‖ = 1 → Sat v f.φ (a v)) → (∀ (p : ℕ) v, p.Prime → q v = p → ¬ p ∣ N → b p = (a v).map (·⁻¹)) →
  (∀ (m : ℕ) (δ : ℝ), m ≠ 0 → m.Coprime N → (∀ v, ‖(N : v.adicCompletion ℚ)‖ = 1 → ∀ z ∈ a v, ht v z ≤ δ) → ‖muT χ b m‖ ≤ dn f.n m * (m : ℝ) ^ δ) ∧
  ∀ p : ℕ, p.Prime → ¬ p ∣ N → ∃ v : Pl ℚ, ‖(N : v.adicCompletion ℚ)‖ = 1 ∧ q v = p ∧ IsInverseEulerSeries (fun k => muT χ b (p ^ k)) ((a v).map fun z => χ p * conj z)
def MaassFormHasAdelicCuspForm : Prop := ClassicalForms.LastCl1

end GeneralLinearForms.ClassicalHecke
