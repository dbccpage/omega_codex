import Gln.AutomorphicForms.GeneralLinear.GammaMultiplicativity.FinitePlaceLemmas

open NumberField IsDedekindDomain Filter Complex RamanujanSelberg Matrix MeasureTheory Polynomial
open scoped Classical ComplexConjugate ENNReal Topology Matrix.Norms.Operator

noncomputable section
namespace GeneralLinearForms.GammaMultiplicativity
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.SymmetricFunctions GeneralLinearForms.RankinSelbergDefinitions GeneralLinearForms.ReductionTheory GeneralLinearForms.ConverseTheoremPreliminaries GeneralLinearForms.GodementJacquet GeneralLinearForms.WhittakerRays GeneralLinearForms.EisensteinSums

variable {k : Type} [Field k] [NumberField k] {n m : ℕ}

def LR (S : Finset (Pl k)) (a : Sys k) (e : Pl k → ℂ) (s L : ℂ) : Prop := HasProd (fun u : {u // u ∉ S} => (eulerFactorPolynomial (a u) (e u * qs u.1 s))⁻¹) L
def iv (a : Sys k) : Sys k := fun u => (a u).map (·⁻¹)
def tn (a b : Sys k) : Sys k := fun u => ten (a u) (b u)
def w3 {u : Pl k} (μ : GL (Fin n) (u.adicCompletion k) →₀ ℂ) (w : GL (Fin n) (u.adicCompletion k) → ℂ) : GL (Fin n) (u.adicCompletion k) → ℂ :=
  act (μ.mapDomain transposeInverse₃) fun g => w (g * (th 1)⁻¹)

variable [AdeleTopologyProperties k]
structure IsPreparedPair (v : Pl k) (c : k) (S : Finset (Pl k)) (a b : Sys k) (r : ℕ) (ϖ : ∀ u : Pl k, (u.adicCompletion k)ˣ) (Φ₁ : G k (m + 1) → ℂ) (Ξ : G k m → ℂ)
    (w : GL (Fin (m + 1)) (v.adicCompletion k) → ℂ) (w' : GL (Fin m) (v.adicCompletion k) → ℂ) (κ : G k (m + 1) → ℂ) (κ' : G k m → ℂ) (t₀ : v.adicCompletion k) : Prop where
  hm : 0 < m
  hv : v ∈ S
  hc : IsUnramifiedCharacterOff c (S : Set (Pl k))
  hϖ : ∀ u, Unif u (ϖ u)
  isPreparedVector : IsPreparedAutomorphicVector c S a r Φ₁
  mgX : HasModerateGrowthOfOrder r Ξ
  invX : IsInvariantRationalUnipotentFromRow m Ξ
  satX : ∀ u ∉ S, Sat u Ξ (b u) ∧ (0 : ℂ) ∉ b u
  fk : WhittakerFactorsAtPlace₂ v c Φ₁ w κ
  fk' : WhittakerFactorsAtPlace₂ v (-c) Ξ w' κ'
  w1 : w 1 ≠ 0 ∧ w' 1 ≠ 0
  t0 : t₀ ≠ 0 ∧ ‖t₀‖ ≤ 1 ∧ ∀ x : v.adicCompletion k, ‖x‖ ≤ ‖t₀‖ → psi (algebraMap k _ c * ev v x) = 1
  wh : IsLocalWhittakerType v c w ∧ IsCongruenceRightInvariant v t₀ w ∧ IsLocalWhittakerType v (-c) w' ∧ IsCongruenceRightInvariant v t₀ w'
  zr : Differentiable ℂ (RamifiedPartIntegral (S.erase v) κ κ') ∧ RamifiedPartIntegral (S.erase v) κ κ' (1 / 2) ≠ 0
def EntireGlobalIntegrals (v : Pl k) (S' : Finset (Pl k)) (a' : Sys k) (e : Pl k → ℂ) (ζ : ℂ) (Γ Γ' bR bL : ℂ → ℂ) (E₁ E₂ E₃ op j j' : ℂ → ℂ) (σ : ℝ) : Prop :=
  Differentiable ℂ E₁ ∧ Differentiable ℂ E₂ ∧ Differentiable ℂ E₃ ∧ Differentiable ℂ op ∧ Differentiable ℂ j ∧ Differentiable ℂ j' ∧ op ≠ 0 ∧ ∃ C₁ C₂ C₃ C₄ C₅ C₆ : ℂ, C₁ ≠ 0 ∧ C₂ ≠ 0 ∧ C₃ ≠ 0 ∧ C₄ ≠ 0 ∧ C₅ ≠ 0 ∧ C₆ ≠ 0 ∧
  ∀ s : ℂ, σ < s.re → ∀ L L', LR S' a' e s L → LR S' (iv a') (fun u => (e u)⁻¹) s L' →
    E₁ s = C₁ * op s * L * bR s ∧ E₂ s = C₂ * j' s * op s * L * bR s ∧ E₃ s = C₃ * Γ' (ζ * (q v : ℂ) ^ (-(s - 1 / 2))) * op s * L * bR s ∧
    E₁ (1 - s) = C₄ * Γ (ζ⁻¹ * (q v : ℂ) ^ (-(s - 1 / 2))) * j s * op (1 - s) * L' * bL s ∧ E₂ (1 - s) = C₅ * Γ (ζ⁻¹ * (q v : ℂ) ^ (-(s - 1 / 2))) * op (1 - s) * L' * bL s ∧
    E₃ (1 - s) = C₆ * j s * op (1 - s) * L' * bL s

end GeneralLinearForms.GammaMultiplicativity
