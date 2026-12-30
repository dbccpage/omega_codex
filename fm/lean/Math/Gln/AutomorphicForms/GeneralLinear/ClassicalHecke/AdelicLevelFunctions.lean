import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteCosets
import Gln.AutomorphicForms.GeneralLinear.ClassicalMaassForms.Adelisation

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalHecke
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.ClassicalMaassForms

section
variable {n N : ℕ}
def IsIntegralWithLastRowModN (v : Pl ℚ) (N : ℕ) (x : GL (Fin (n + 1)) (v.adicCompletion ℚ)) (c : ℤ) : Prop := x ∈ KO v (n + 1) ∧
  ∀ b, ‖(x.val - (c : v.adicCompletion ℚ) • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) (v.adicCompletion ℚ))) (Fin.last n) b‖ ≤ ‖(N : v.adicCompletion ℚ)‖
def K0 (N : ℕ) (κ : G ℚ (n + 1)) (c : ℤ) : Prop := IsCoprime c (N : ℤ) ∧ glInfiniteComponent κ = 1 ∧ ∀ v, IsIntegralWithLastRowModN v N (gv v κ) c ∧ (‖(N : v.adicCompletion ℚ)‖ = 1 → gv v κ = 1)
def HasNebentypusLevel (χ : DirichletCharacter ℂ N) (Ψ : G ℚ (n + 1) → ℂ) : Prop := ∀ κ c, K0 N κ c → ∀ g, χ (c : ℤ) * Ψ (g * κ) = Ψ g
def muT (χ : DirichletCharacter ℂ N) (b : ℕ → Multiset ℂ) (m : ℕ) : ℂ := χ m * ∏ p ∈ m.primeFactors, SphericalZetaIntegral.hZ (b p) (m.factorization p)
def IsLevelFunctionWithCharacter (χ : DirichletCharacter ℂ N) (M : (Ad ℚ)ˣ) (Ψ : G ℚ (n + 1) → ℂ) : Prop := N ≠ 0 ∧ (∀ v, pv v M.val = N) ∧ IsInvariantRationalUnipotentFromRow (n + 1) Ψ ∧ Lev Set.univ M Ψ ∧ HasNebentypusLevel χ Ψ
end

def St_cor : Prop := ∀ (n N : ℕ) (c : ℤ), 0 < n → IsCoprime c (N : ℤ) → ∃ (σ : SpecialLinearGroup (Fin (n + 1)) ℤ) (d : ℤ), (N : ℤ) ∣ c * d - 1 ∧
  (∀ b, (N : ℤ) ∣ (σ.val - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) (Fin.last n) b) ∧ ∀ b, (N : ℤ) ∣ ((σ⁻¹).val - d • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) (Fin.last n) b
def St_row : Prop := ∀ (n N : ℕ) (v : Pl ℚ) (c d : ℤ), (∀ x y : GL (Fin (n + 1)) (v.adicCompletion ℚ), IsIntegralWithLastRowModN v N x c → (IsIntegralWithLastRowModN v N y d → IsIntegralWithLastRowModN v N (x * y) (c * d)) ∧ ((N : ℤ) ∣ c * d - 1 → IsIntegralWithLastRowModN v N x⁻¹ d)) ∧
  ∀ σ : SpecialLinearGroup (Fin (n + 1)) ℤ, (∀ b, (N : ℤ) ∣ (σ.val - c • (1 : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ)) (Fin.last n) b) → IsIntegralWithLastRowModN v N (gv v (specialLinearIntToAdelic σ)) c
def St_k0 : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (_ : CompletionRealEquiv τ) (φ : GL (Fin (n + 1)) ℝ → ℂ) (Φ : G ℚ (n + 1) → ℂ), 0 < n → N ≠ 0 →
  (∀ γ : SpecialLinearGroup (Fin (n + 1)) ℤ, (∀ b : Fin n, (N : ℤ) ∣ γ.val (Fin.last n) b.castSucc) → ∀ g, φ (integralToRealGL γ * g) = χ (γ.val (Fin.last n) (Fin.last n) : ℤ) * φ g) →
  IsAdelicExtensionByZero τ {Fin.last n} N φ Φ → HasNebentypusLevel χ Φ
def CharacterLevelSubspaceStable : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N), ∃ P : Submodule ℂ (G ℚ (n + 1) → ℂ), (∀ Ψ, Ψ ∈ P ↔ HasNebentypusLevel χ Ψ) ∧ ∀ M : (Ad ℚ)ˣ, (∀ v, pv v M.val = N) → IsStableUnderCentreAndUnramified M P
def RationalInfinityToFiniteTransfer : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (M : (Ad ℚ)ˣ) (Ψ : G ℚ (n + 1) → ℂ) (γ : GL (Fin (n + 1)) ℚ) (c : ℤ) (y : G ℚ (n + 1)) (x : GL (Fin (n + 1)) ℝ), IsLevelFunctionWithCharacter χ M Ψ →
  IsCoprime c (N : ℤ) → glInfiniteComponent y = 1 → (∀ w, (gv w y = gv w (rat γ) ∧ ‖(N : w.adicCompletion ℚ)‖ = 1) ∨ (gv w y = 1 ∧ IsIntegralWithLastRowModN w N (gv w (rat γ)) c)) →
  Ψ (infinitePlaceEmbedding _ e (GeneralLinearGroup.map (algebraMap ℚ ℝ) γ * x)) = χ (c : ℤ) * Ψ (infinitePlaceEmbedding _ e x * y⁻¹)
def St_up : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (M : (Ad ℚ)ˣ) (Ψ : G ℚ (n + 1) → ℂ) (p k : ℕ) (v : Pl ℚ) (C : Fin (n + 1) → Fin (n + 1) → ℕ) (x : GL (Fin (n + 1)) ℝ), IsLevelFunctionWithCharacter χ M Ψ →
  p.Prime → q v = p → ¬ p ∣ N → C ∈ HermiteNormalForms (n + 1) (p ^ k) → Ψ (infinitePlaceEmbedding _ e (realGLOfMatrix C * x)) = χ (C (Fin.last n) (Fin.last n) : ℕ) * Ψ (infinitePlaceEmbedding _ e x * finitePlaceEmbedding v (natMatrixToGL _ C)⁻¹)
def IntegralUnipotentInvariance : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (M : (Ad ℚ)ˣ) (Ψ : G ℚ (n + 1) → ℂ) (σ : SpecialLinearGroup (Fin (n + 1)) ℤ) (x : GL (Fin (n + 1)) ℝ), IsLevelFunctionWithCharacter χ M Ψ → IsUpperUnipotent σ.val →
  Ψ (infinitePlaceEmbedding _ e (integralToRealGL σ * x)) = Ψ (infinitePlaceEmbedding _ e x)
def HeckePrimePowerSatakeAction : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (M : (Ad ℚ)ˣ) (Ψ : G ℚ (n + 1) → ℂ) (p k : ℕ) (v : Pl ℚ) (a : Multiset ℂ), IsLevelFunctionWithCharacter χ M Ψ → p.Prime → q v = p → ¬ p ∣ N → Sat v Ψ a → (0 : ℂ) ∉ a →
  Tm χ (p ^ k) (fun x => Ψ (infinitePlaceEmbedding _ e x)) = fun x => χ p ^ k * SphericalZetaIntegral.hZ (a.map (·⁻¹)) k * Ψ (infinitePlaceEmbedding _ e x)
def HeckeMultiplierMultiplicativeBound : Prop := ∀ (N : ℕ) (χ : DirichletCharacter ℂ N) (b : ℕ → Multiset ℂ), (∀ m m' : ℕ, m.Coprime m' → muT χ b (m * m') = muT χ b m * muT χ b m') ∧ (∀ p k : ℕ, p.Prime → muT χ b (p ^ k) = χ p ^ k * SphericalZetaIntegral.hZ (b p) k) ∧
  ∀ (n m : ℕ) (δ : ℝ), m ≠ 0 → m.Coprime N → (∀ p : ℕ, p.Prime → ¬ p ∣ N → (b p).card = n ∧ ∀ z ∈ b p, ‖z‖ ≤ (p : ℝ) ^ δ) → ‖muT χ b m‖ ≤ dn n m * (m : ℝ) ^ δ
def St_mu : Prop := ∀ (n N : ℕ) (χ : DirichletCharacter ℂ N) (τ : ℚ →+* ℂ) (e : CompletionRealEquiv τ) (M : (Ad ℚ)ˣ) (Ψ : G ℚ (n + 1) → ℂ) (b : ℕ → Multiset ℂ), IsLevelFunctionWithCharacter χ M Ψ →
  (∀ (p : ℕ), p.Prime → ¬ p ∣ N → ∃ v a, q v = p ∧ Sat v Ψ a ∧ (0 : ℂ) ∉ a ∧ b p = a.map (·⁻¹)) → ∀ m : ℕ, m ≠ 0 → m.Coprime N → Tm χ m (fun x => Ψ (infinitePlaceEmbedding _ e x)) = fun x => muT χ b m * Ψ (infinitePlaceEmbedding _ e x)

end GeneralLinearForms.ClassicalHecke
