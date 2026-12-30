import Gln.AutomorphicForms.GeneralLinear.ClassicalHecke.HermiteNormalForms

open NumberField IsDedekindDomain Complex RamanujanSelberg Matrix
open scoped ComplexConjugate Classical MatrixGroups

noncomputable section
namespace GeneralLinearForms.ClassicalHecke
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.ClassicalForms GeneralLinearForms.RankinSelbergDefinitions

def natMatrixToGL (A : Type) [CommRing A] {n : ℕ} (C : Fin n → Fin n → ℕ) : GL (Fin n) A := if h : IsUnit (cst A C) then h.unit else 1

def HermiteFormMatrixEntries : Prop := ∀ (n m : ℕ) (C : Fin n → Fin n → ℕ), C ∈ HermiteNormalForms n m → realGLOfMatrix C = natMatrixToGL ℝ C ∧ ∀ (A : Type) [CommRing A], IsUnit (m : A) → (natMatrixToGL A C).val = cst A C
def RatFinitePlacesPrimes : Prop := (∀ p : ℕ, p.Prime → ∃ v : Pl ℚ, q v = p) ∧ (∀ v : Pl ℚ, ∃ p : ℕ, p.Prime ∧ q v = p) ∧ ∀ (v : Pl ℚ) (p : ℕ), p.Prime → q v = p → ∀ N : ℕ, (N : 𝓞 ℚ) ∈ v.asIdeal ↔ p ∣ N
def St_q3 : Prop := ∀ (v : Pl ℚ) (p : ℕ), p.Prime → q v = p → (∃ ϖ : (v.adicCompletion ℚ)ˣ, ϖ.val = (p : v.adicCompletion ℚ) ∧ Unif v ϖ) ∧ (∀ w : Pl ℚ, w ≠ v → ‖(p : w.adicCompletion ℚ)‖ = 1) ∧
  (∀ t : ℤ, ‖(t : v.adicCompletion ℚ)‖ ≤ 1 ∧ (‖(t : v.adicCompletion ℚ)‖ = 1 ↔ ¬ (p : ℤ) ∣ t)) ∧
  (∀ (e : ℕ) (r : v.adicCompletionIntegers ℚ), ∃ t : ℕ, t < p ^ e ∧ ((p ^ e : ℕ) : v.adicCompletionIntegers ℚ) ∣ r - t) ∧
  ∀ (e : ℕ) (t : ℤ), ((p ^ e : ℕ) : v.adicCompletionIntegers ℚ) ∣ (t : v.adicCompletionIntegers ℚ) → ((p ^ e : ℕ) : ℤ) ∣ t
def HermiteCosetSurjective : Prop := ∀ (n p k : ℕ) (v : Pl ℚ) (x : GL (Fin n) (v.adicCompletion ℚ)), p.Prime → q v = p → MatrixZetaIntegrals.Inv x → SpinorDefinitions.od (GeneralLinearGroup.det x).val = k →
  ∃ C ∈ HermiteNormalForms n (p ^ k), ∃ κ ∈ KO v n, x = transposeInverse₃ (natMatrixToGL _ C)⁻¹ * κ
def HermiteCosetInjective : Prop := ∀ (n p k : ℕ) (v : Pl ℚ) (C D : Fin n → Fin n → ℕ), p.Prime → q v = p → C ∈ HermiteNormalForms n (p ^ k) → D ∈ HermiteNormalForms n (p ^ k) → ∀ κ ∈ KO v n, transposeInverse₃ (natMatrixToGL (v.adicCompletion ℚ) D)⁻¹ = transposeInverse₃ (natMatrixToGL _ C)⁻¹ * κ → C = D
def St_bij : Prop := ∀ (n p k : ℕ) (v : Pl ℚ), p.Prime → q v = p → Set.BijOn (fun C => (QuotientGroup.mk (transposeInverse₃ (natMatrixToGL (v.adicCompletion ℚ) C)⁻¹) : GL (Fin n) (v.adicCompletion ℚ) ⧸ KO v n)) (HermiteNormalForms n (p ^ k))
  {x | MatrixZetaIntegrals.Inv x.out ∧ SpinorDefinitions.od (GeneralLinearGroup.det x.out).val = k}
def St_sum : Prop := ∀ (n p k : ℕ) (v : Pl ℚ) (Ψ : G ℚ n → ℂ) (a : Multiset ℂ) (g : G ℚ n), p.Prime → q v = p → Sat v Ψ a → (0 : ℂ) ∉ a →
  ∑ C ∈ HermiteNormalForms n (p ^ k), Ψ (g * finitePlaceEmbedding v (natMatrixToGL _ C)⁻¹) = (√p : ℂ) ^ (k * (n - 1)) * SphericalZetaIntegral.hZ (a.map (·⁻¹)) k * Ψ g

end GeneralLinearForms.ClassicalHecke
