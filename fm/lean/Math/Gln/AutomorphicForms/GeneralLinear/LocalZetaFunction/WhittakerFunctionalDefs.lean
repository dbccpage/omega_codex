import Gln.AutomorphicForms.GeneralLinear.LocalZetaFunction.EisensteinFactorization
import Gln.AutomorphicForms.GeneralLinear.IwahoriForms.UnramifiedPrincipalSeriesMap
import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.ZariskiDensityLaurent

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology

noncomputable section
namespace GeneralLinearForms.LocalZetaFunction
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.AdelicAnalysis GeneralLinearForms.SpinorDefinitions GeneralLinearForms.MatrixZetaIntegrals GeneralLinearForms.MirabolicExpansion GeneralLinearForms.GammaMultiplicativity GeneralLinearForms.EisensteinSums

section
variable {k : Type} [Field k] [NumberField k] (v : Pl k) {n : ℕ}
def psN (c : k) (y : GL (Fin n) (v.adicCompletion k)) : ℂ := psi (algebraMap k _ c * ev v (sup 0 y))
def IsNr (r : ℤ) (J : Subgroup (GL (Fin n) (v.adicCompletion k))) : Prop := ∀ y, y ∈ J ↔ Uni y ∧ ∀ a b : Fin n, a < b → ‖y.val a b‖ ≤ (q v : ℝ) ^ (r * ((b.val : ℤ) - a.val))
def eN (c : k) (ν : Measure (GL (Fin n) (v.adicCompletion k))) (θ : GL (Fin n) (v.adicCompletion k) → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : ℂ := ∫ y, θ (g * y) * conj (psN v c y) ∂ν
def dN (n : ℕ) : ℤ := ∑ a : Fin n, ∑ b : Fin n, if a < b then (b.val : ℤ) - a.val else 0
def IsLam (c : k) (F : GL (Fin n) (v.adicCompletion k) → ℂ) (ℓ : ℂ) : Prop := ∃ r₀ : ℤ, ∀ r ≥ r₀, ∀ J ν, IsNr v r J → IsHaarProbabilityOn J ν → (q v : ℂ) ^ (r * dN n) * eN v c ν F (wl n) = ℓ
def chX (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (β : List ℂ) (i : ℕ) (t : (v.adicCompletion k)ˣ) : ℂ := ξ i t * IwahoriForms.chU v β i t
def ChM (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) : Prop := (∀ i t t', χ i (t * t') = χ i t * χ i t') ∧ ∀ i t, χ i t ≠ 0
def IsTrivialOnOneUnits (t : (v.adicCompletion k)) (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) : Prop := ∀ i (x : (v.adicCompletion k)ˣ), ‖x.val - 1‖ ≤ ‖t‖ → χ i x = 1
def InC (U : Set (GL (Fin n) (v.adicCompletion k))) (g : GL (Fin n) (v.adicCompletion k)) : Prop := ∃ y t, ∃ y' ∈ U, Uni y ∧ g = y * dg t * wl n * y'
structure OpenCellSection (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (U : Subgroup (GL (Fin n) (v.adicCompletion k))) (F : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop where
  ind : Ind χ F
  uni : (∀ y ∈ U, Uni y) ∧ IsCompact (U : Set (GL (Fin n) (v.adicCompletion k))) ∧ ∃ t : (v.adicCompletion k), t ≠ 0 ∧ ∀ y, Uni y → (∀ a b, a ≠ b → ‖y.val a b‖ ≤ ‖t‖) → y ∈ U
  one : ∀ y ∈ U, F (wl n * y) = 1
  sup : ∀ g, F g ≠ 0 → InC v U g
def IsUnipotentCongruenceSubgroup (t : (v.adicCompletion k)) (U : Subgroup (GL (Fin n) (v.adicCompletion k))) : Prop := ∀ y, y ∈ U ↔ Uni y ∧ ∀ a b, a ≠ b → ‖y.val a b‖ ≤ ‖t‖
def IsInducedModelOf (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) (Φ : G k n → ℂ) (F : GL (Fin n) (v.adicCompletion k) → ℂ) : Prop := Ind χ F ∧ (∃ t : (v.adicCompletion k), t ≠ 0 ∧ HasLevelAlong v (MonoidHom.id _) t F) ∧
  ∀ m : GL (Fin n) (v.adicCompletion k) →₀ ℂ, act m F = 0 → aJ v m Φ = 0
def E0 (t₁ : (v.adicCompletion k)) (χ : ℕ → (v.adicCompletion k)ˣ → ℂ) : GL (Fin n) (v.adicCompletion k) → ℂ := Classical.epsilon fun F => ∃ U, IsUnipotentCongruenceSubgroup v t₁ U ∧ OpenCellSection v χ U F
def Wbt (c : k) (t₁ : (v.adicCompletion k)) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) (β : Fin n → ℂ) (g : GL (Fin n) (v.adicCompletion k)) : ℂ := Classical.epsilon fun ℓ => IsLam v c (fun x => E0 v t₁ (chX v ξ (List.ofFn β)) (x * g)) ℓ
def sectionMulLastRowEntry (i : ℕ) (F : GL (Fin i) (v.adicCompletion k) → ℂ) (z : ℂ) (t : (v.adicCompletion k)) (ξn : (v.adicCompletion k)ˣ →* ℂ) (x : GL (Fin (i + 1)) (v.adicCompletion k)) : ℂ := (if h : lr x 0 ≠ 0 then ξn (Units.mk0 _ h) else 0) * sv v i F z t x
def th1 (θ : (Ad k)ˣ →* ℂ) : G k 1 → ℂ := fun g => θ (GeneralLinearGroup.det g)
def shiftedPowerSystem {A : ℕ} (e : ℕ → Pl k → ℂ) (s : ℕ) (z : Fin A → ℝ) : Sys k := fun u => Finset.univ.val.map fun j : Fin A => e (s + j.val) u * (((q u) ^ (-z j) : ℝ) : ℂ)
def ThX (S : Finset (Pl k)) (θ : ℕ → (Ad k)ˣ →* ℂ) (e : ℕ → Pl k → ℂ) (ξ : ℕ → (v.adicCompletion k)ˣ →* ℂ) : Prop := ∀ i, IsChar (θ i) ∧ (∀ u ∉ S, IsUnramifiedWithValueAt (θ i) u (e i u)) ∧ ∀ t, ξ i t = cu (θ i) v t
end

end GeneralLinearForms.LocalZetaFunction
